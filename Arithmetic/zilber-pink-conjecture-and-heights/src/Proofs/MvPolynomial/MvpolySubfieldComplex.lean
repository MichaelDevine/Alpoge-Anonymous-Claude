import Proofs.General.AuxDefs62
import Proofs.MvPolynomial.MvpolyMatrixComplexEq26
import Proofs.MvPolynomial.MvpolyMatrixFinrank43

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279
open Finsupp (degree mapDomain)
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.F (aux_sym_223 aux_sym_4243)
open aux_sym_2832.C (aux_sym_1403 eq_of_complex_lem_632 aux_eq_lem_2940 eval_eq_of_complex_lem_14 aux_sym_18)
variable {A A' κ κ' ι : Type} {X W : Set A}

abbrev aux_sym_5862 (a : κ → ℂ) (b : ι → ℂ) (i : κ × ι) : ℂ := a i.1 * b i.2
theorem aux_sym_591 {a : κ → ℂ} {b : ι → ℂ} (u : a ≠ 0) (v : b ≠ 0) : aux_sym_5862 a b ≠ 0 :=
  let ⟨i, u⟩ := Function.ne_iff.1 u
  let ⟨j, v⟩ := Function.ne_iff.1 v
  Function.ne_iff.2 ⟨(i, j), mul_ne_zero u v⟩
theorem of_complex_lem_365 {a a' : κ → ℂ} {b b' : ι → ℂ} : aux_sym_5591 a a' → aux_sym_5591 b b' → aux_sym_5591 (aux_sym_5862 a b) (aux_sym_5862 a' b') := by
  rintro ⟨s, u, rfl⟩ ⟨t, v, rfl⟩
  exact ⟨s * t, mul_ne_zero u v, funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem mem_of_subfield_complex_lem_2 {K : Subfield ℂ} {a : κ → ℂ} {b : ι → ℂ} (u : ∀ i j, a i / a j ∈ K) (v : ∀ i j, b i / b j ∈ K) (i j) :
    aux_sym_5862 a b i / aux_sym_5862 a b j ∈ K := by
  rw [aux_sym_5862, aux_sym_5862, mul_div_mul_comm]
  exact mul_mem (u _ _) (v _ _)
theorem eq_of_complex_lem_363 (a : κ → ℂ) (b : ι → ℂ) (d : κ × ι →₀ ℕ) :
    aux_sym_1403 (aux_sym_5862 a b) d = aux_sym_1403 a (mapDomain Prod.fst d) * aux_sym_1403 b (mapDomain Prod.snd d) := by rw [aux_eq_lem_2940, aux_eq_lem_2940, ← eq_of_complex_lem_632]
theorem aux_lem_17285 (f : κ → ι) (d : κ →₀ ℕ) : degree (mapDomain f d) = degree d := by
  induction d using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add a b u v => rw [Finsupp.mapDomain_add, map_add, map_add, u, v]
  | single k e => simp
theorem of_mvpoly_lem_291 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {d} (a : d ∈ P.support) : degree d = n :=
  by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n)
theorem aux_sym_9434 {θ : A → κ → ℂ} : aux_sym_223 X (aux_sym_4243 θ) W ↔ W ⊆ X ∧ ∀ p ∈ X, p ∉ W →
    ∃ (n : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous n ∧ (∀ q ∈ W, eval (θ q) P = 0) ∧ eval (θ p) P ≠ 0 := by
  refine ⟨?_, fun ⟨s, h⟩ => ⟨{f ∈ aux_sym_4243 θ | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun f a => a.2 q m⟩)
    fun p m => by_contra fun n => let ⟨k, P, a, b, c⟩ := h p m.1 n; c (m.2 _ ⟨⟨k, P, a, fun _ => trivial, rfl⟩, b⟩)⟩⟩
  rintro ⟨T, s, rfl⟩
  refine ⟨fun _ h => h.1, fun p m n => by_contra fun c => n ⟨m, fun f a => by_contra fun z => c ?_⟩⟩
  obtain ⟨k, P, u, -, rfl⟩ := s a
  exact ⟨k, P, u, fun q h => h.2 _ a, z⟩
theorem aux_sym_9758 {X' S : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} (c : aux_sym_223 X' (aux_sym_4243 θ') S) (J : A → A') (f : κ' → κ) (s : W ⊆ X)
    (h : ∀ p ∈ X, J p ∈ X' ∧ (∀ i, θ p (f i) = θ' (J p) i) ∧ (p ∈ W ↔ J p ∈ S)) : aux_sym_223 X (aux_sym_4243 θ) W := aux_sym_9434.2 ⟨s, fun p m n => by
  obtain ⟨k, P, u, v, w⟩ := (aux_sym_9434.1 c).2 _ (h p m).1 (mt (h p m).2.2.2 n)
  have e : ∀ q ∈ X, eval (θ q) (rename f P) = eval (θ' (J q)) P := fun q a =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext (h q a).2.1))
  exact ⟨k, _, u.rename_isHomogeneous, fun q a => (e q (s a)).trans (v _ ((h q (s a)).2.2.1 a)), (e p m).trans_ne w⟩⟩
theorem aux_sym_429 {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (c : aux_sym_223 X (aux_sym_4243 θ') W) (f : κ' → κ) (h : ∀ p i, θ p (f i) = θ' p i) :
    aux_sym_223 X (aux_sym_4243 θ) W := aux_sym_9758 c id f (aux_sym_9434.1 c).1 fun p m => ⟨m, h p, Iff.rfl⟩
theorem aux_sym_287 {τ : Type} (s : Finset τ) (Q : τ → MvPolynomial κ ℂ) (R : τ → MvPolynomial ι ℂ) {m n : ℕ}
    (h : ∀ t ∈ s, (Q t).IsHomogeneous m ∧ (R t).IsHomogeneous n) (i : κ) (j : ι) : ∃ G : MvPolynomial (κ × ι) ℂ,
    G.IsHomogeneous (m + n) ∧ ∀ a b, eval (aux_sym_5862 a b) G = b j ^ m * a i ^ n * ∑ t ∈ s, eval a (Q t) * eval b (R t) := by
  refine ⟨∑ t ∈ s, rename (·, j) (Q t) * rename (i, ·) (R t), IsHomogeneous.sum _ _ _ fun t a =>
    (h t a).1.rename_isHomogeneous.mul (h t a).2.rename_isHomogeneous, fun a b => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t u => ?_
  rw [map_mul, eval_rename, eval_rename, show (aux_sym_5862 a b ∘ (·, j)) = b j • a from funext fun _ => mul_comm _ _,
    show (aux_sym_5862 a b ∘ (i, ·)) = a i • b from rfl, aux_sym_4804.aux_lem_5346 (h t u).1, aux_sym_4804.aux_lem_5346 (h t u).2]
  ring
theorem aux_sym_60 (φ : A → κ → ℂ) {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ} (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → φ' p ≠ 0 ∧ ψ p ≠ 0 ∧
    ∃ (t : Finset (κ × ι →₀ ℕ)) (c : (κ × ι →₀ ℕ) → ℂ) (n m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ (∀ d ∈ t, degree d = n ∧
      ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * aux_sym_1403 (φ q) (mapDomain Prod.fst d)) ∧
      (∀ q ∈ W, ∑ d ∈ t, c d * aux_sym_1403 (aux_sym_5862 (φ q) (ψ q)) d = 0) ∧ ∑ d ∈ t, c d * aux_sym_1403 (aux_sym_5862 (φ p) (ψ p)) d ≠ 0) :
    aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (φ' p) (ψ p)) W := aux_sym_9434.2 ⟨s, fun p a b => by
  obtain ⟨u, v, t, c, n, m, μ, m0, k, z, z0⟩ := h p a b
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  choose! k Q hQ aux_sym_1855 using k
  obtain ⟨G, hG, e⟩ := aux_sym_287 t Q (fun d => monomial (mapDomain Prod.snd d) (c d))
    (fun d a => ⟨hQ d a, isHomogeneous_monomial _ ((aux_lem_17285 _ d).trans (k d a))⟩) i j
  have e' : ∀ q ∈ X, eval (aux_sym_5862 (φ' q) (ψ q)) G = ψ q j ^ m * φ' q i ^ n * (μ q * ∑ d ∈ t, c d * aux_sym_1403 (aux_sym_5862 (φ q) (ψ q)) d) := fun q a => by
    rw [e, Finset.mul_sum _ _ (μ q)]
    exact congrArg _ (Finset.sum_congr rfl fun d b => by rw [aux_sym_1855 d b q a, eval_eq_of_complex_lem_14, eq_of_complex_lem_363]; ring)
  exact ⟨_, G, hG, fun q w => by rw [e' q (s w), z q w, mul_zero, mul_zero],
    (e' p a).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) (mul_ne_zero m0 z0))⟩⟩
theorem eval_eq_of_complex_lem_21 (y : κ → ℂ) (P : MvPolynomial κ ℂ) : eval y P = ∑ d ∈ P.support, P.coeff d * aux_sym_1403 y d := eval_eq _ _

theorem aux_decl_209 (l : aux_sym_2832.aux_sym_3875) (aux_sym_8407 : aux_sym_2832.aux_sym_10729) {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} (D : aux_sym_2832.AuxNs462 g r M 𝔲) (t : A → aux_sym_3628 (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ aux_sym_2832.aux_sym_10858 g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (aux_sym_2832.co M (t p)) (ψ p)) W) : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (D.θ (t p)) (ψ p)) W := by
  classical
  obtain ⟨s, c⟩ := aux_sym_9434.1 c
  refine aux_sym_60 (fun p => aux_sym_2832.co M (t p)) s fun p a b => ⟨D.model.ne _ (ht p a).1, (ht p a).2, ?_⟩
  obtain ⟨n, P, hP, z, z0⟩ := c p a b
  rw [eval_eq_of_complex_lem_21, ← Finset.sum_fiberwise_of_maps_to fun d => Finset.mem_image_of_mem fun d => aux_sym_18 𝔲 (mapDomain Prod.fst d)] at z0
  obtain ⟨f, aux_sym_2417, z0⟩ := Finset.exists_ne_zero_of_sum_ne_zero z0
  obtain ⟨δ, m, n0, hj⟩ := D.gen _ (ht p a).1 ((P.support.filter fun d => aux_sym_18 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => aux_sym_2832.C.aux_lem_15053 (by rw [aux_lem_17285, aux_lem_17285, of_mvpoly_lem_291 hP u.1, of_mvpoly_lem_291 hP u'.1]) (u.2.trans u'.2.symm))
  refine ⟨_, _, n, m, fun q => aux_sym_1403 (aux_sym_2832.co M (t q)) δ, aux_sym_2832.C.aux_iff_lem_1413.2 n0, fun d u => ⟨of_mvpoly_lem_291 hP (Finset.mem_filter.1 u).1, ?_⟩,
    fun q w => aux_sym_2832.C.aux_sym_4106 _ _ _ (fun S => ?_) f aux_sym_2417, z0⟩
  · obtain ⟨j, hj⟩ := hj _ (Finset.mem_image_of_mem _ u)
    refine ⟨∏ i, .X (j i), by
      simpa using IsHomogeneous.prod Finset.univ (fun i => .X (j i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, fun q _ => ?_⟩
    rw [mul_comm, ← aux_sym_2832.C.aux_eq_lem_2507, hj, aux_sym_2832.C.sum_prod_eq_of_finset_lem_2, map_prod]
    simp only [eval_X]; rfl
  · have m := (ht q (s w)).1
    obtain ⟨q', w', e1, e2⟩ := st q w _ ((aux_sym_2832.C.aux_lem_8873 l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
    rw [← z q' w', eval_eq_of_complex_lem_21, e1, e2]
    exact Finset.sum_congr rfl fun d _ => by
      rw [eq_of_complex_lem_363, eq_of_complex_lem_363, aux_sym_2832.C.aux_eq_lem_8435 l aux_sym_8407 m (aux_sym_2832.C.aux_lem_6210 D.symm S.toAdd.2), mul_assoc, mul_assoc (aux_sym_9078.ex _), mul_comm (_ * _)]; rfl

theorem of_complex_lem_702 (x : AuxStruct44) {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : auxDef_688 e) {M : ℕ} (aux_sym_9946 : 3 ∣ M) {κ₂ : Type} [Fintype κ]
    [Fintype κ'] [Fintype κ₂] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {θ' : aux_sym_3583 D'.n ℝ → κ' → ℂ} {Θ : aux_sym_3583 E.n ℝ → κ₂ → ℂ} {𝒯 h_step_53088 𝒮} (B : D.Base M θ 𝒯)
    (B' : D'.Base M θ' h_step_53088) (B₂ : E.Base M Θ 𝒮) (y : A → aux_sym_3583 D.n ℝ) (y' : A → aux_sym_3583 D'.n ℝ) {ψ : A → ι → ℂ}
    (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D'.X ∧ ψ p ≠ 0) (c : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (Θ (aux_sym_5035 e (y p) (y' p))) (ψ p)) W) :
    aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (aux_sym_5862 (θ (y p)) (θ' (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := aux_sym_9434.1 c
  obtain ⟨k, aux_sym_5270, aux_sym_4002⟩ := B.full
  obtain ⟨k', h_step_45392, h_step_11341⟩ := B'.full
  obtain ⟨l, -, aux_sym_9634⟩ := B₂.full
  refine aux_sym_60 (fun p => Θ (aux_sym_5035 e (y p) (y' p))) s fun p a b => ?_
  have u := B.model.ne _ (hy p a).1
  have u' := B'.model.ne _ (hy p a).2.1
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  obtain ⟨i, v⟩ := Function.ne_iff.1 u
  obtain ⟨i', v'⟩ := Function.ne_iff.1 u'
  refine ⟨aux_sym_591 u u', (hy p a).2.2, (P ^ (k * k')).support, fun d => (P ^ (k * k')).coeff d, j * (k * k'), l * j * k' + l * j * k,
    fun q => θ' (y' q) i' ^ (l * j * k') * θ (y q) i ^ (l * j * k), mul_ne_zero (pow_ne_zero _ v') (pow_ne_zero _ v),
    fun d w => ⟨of_mvpoly_lem_291 (hP.pow _) w, ?_⟩, fun q w => by rw [← eval_eq_of_complex_lem_21, map_pow, z q w, zero_pow (mul_pos aux_sym_5270 h_step_45392).ne'],
    by rw [← eval_eq_of_complex_lem_21, map_pow]; exact pow_ne_zero _ z0⟩
  have f1 : E.AuxStruct153 M (l * (j * (k * k'))) fun u => aux_sym_1403 (Θ u) (mapDomain Prod.fst d) := (aux_sym_9634 _ _).2 ⟨_, isHomogeneous_monomial 1
    ((aux_lem_17285 _ d).trans (of_mvpoly_lem_291 (hP.pow _) w)), fun _ _ => by rw [eval_eq_of_complex_lem_14, one_mul]⟩
  have f2 := f1
  rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
  rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
  obtain ⟨N, Q, R, ho, q⟩ := aux_sym_4804.aux_sym_6831 D.X D'.X θ θ' (fun p q => aux_sym_1403 (Θ (aux_sym_5035 e p q)) (mapDomain Prod.fst d)) _ _
    (fun q hq => (aux_sym_4002 _ _).1 (aux_lem_24414 h x.ch x.lv aux_sym_9946 f1 x.cone hq)) fun p hp => (h_step_11341 _ _).1 (aux_lem_877 h x.ch x.lv aux_sym_9946 f2 x.cone hp)
  obtain ⟨G, hG, h_step_37178⟩ := aux_sym_287 Finset.univ Q R (fun t _ => ho t) i i'
  exact ⟨G, hG, fun t w => (h_step_37178 _ _).trans (congrArg _ (q _ (hy t w).1 _ (hy t w).2.1).symm)⟩
end AuxNs1671.T
