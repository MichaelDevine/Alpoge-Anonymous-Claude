import Proofs.Matrix.MatrixDetLinearMap21
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6279
open Matrix aux_sym_6671.L MvPolynomial
open aux_sym_9078.F (aux_sym_4243)
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : auxDef_688 e) (ch : N.aux_sym_8136) {f : aux_sym_3583 E.n ℝ → ℂ}
  {x : aux_sym_3583 D.n ℝ} {x' : aux_sym_3583 D'.n ℝ}

theorem eq_of_complex_lem_867 {κ κ' : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (θ' : aux_sym_3583 D'.n ℝ → κ' → ℂ) (p : κ × κ') :
    aux_sym_2838 e θ θ' (aux_sym_5035 e x x') p = θ x p.1 * θ' x' p.2 := by rw [aux_sym_2838, aux_eq_lem_4363, aux_eq_lem_14707]
theorem mem_of_complex_lem_123 {κ : Type} {s : aux_sym_3583 E.n ℝ → κ → ℂ} (m : ∀ i, (fun z => s z i) ∈ E.aux_sym_4913) (P : MvPolynomial κ ℂ) :
    (fun z => eval (s z) P) ∈ E.aux_sym_4913 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact (aux_sym_10665.P.aux_sym_10006 E).algebraMap_mem a
  | add p q a b => simp only [map_add]; exact (aux_sym_10665.P.aux_sym_10006 E).add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact (aux_sym_10665.P.aux_sym_10006 E).mul_mem a (m i)
theorem pull {F : AuxStruct54} (j : Fin F.n → Fin E.n) (k : ∀ z ∈ E.X, (fun i => z (j i)) ∈ F.X ∧
    F.co F.y₀ (fun i => z (j i)) = fun i => E.co E.y₀ z (j i)) {g : aux_sym_3583 F.n ℝ → ℂ} (m : g ∈ F.aux_sym_4913) :
    (fun z : aux_sym_3583 E.n ℝ => g fun i => z (j i)) ∈ E.aux_sym_4913 := by
  obtain ⟨⟨φ, d, q⟩, C, w, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ i => ξ (j i), d.comp (differentiable_pi.2 fun i => differentiable_apply (j i)).differentiableOn ?_,
    fun z b => (q _ (k z b).1).trans (congrArg φ (k z b).2)⟩, |C|, w, fun z b => (c _ (k z b).1).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (add_le_add le_rfl
        ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z (j i))) w)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) w) (abs_nonneg C))⟩
  rintro _ ⟨z, b, rfl⟩
  exact ⟨_, (k z b).1, (k z b).2⟩
include h
theorem aux_sym_6938 {C : ℝ} {k : ℕ} (c : ∀ y ∈ E.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    ‖f (aux_sym_5035 e x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (c _ ((aux_iff_lem_1557 h x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (norm_le_lem_144 x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
include ch
theorem mem_of_complex_lem_82 {g : aux_sym_3583 D.n ℝ → ℂ} (m : g ∈ D.aux_sym_4913) : (fun z : aux_sym_3583 E.n ℝ => g fun i => z (e (.inl i))) ∈ E.aux_sym_4913 :=
  pull (fun i => e (.inl i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := aux_sym_1815 e z
    have := (aux_iff_lem_1557 h u v).1 b
    rw [aux_eq_lem_6504 h ch this.1 this.2, aux_eq_lem_4363, aux_eq_lem_4363]
    exact ⟨this.1, rfl⟩) m
theorem mem_of_complex_lem_200 {g : aux_sym_3583 D'.n ℝ → ℂ} (m : g ∈ D'.aux_sym_4913) : (fun z : aux_sym_3583 E.n ℝ => g fun i => z (e (.inr i))) ∈ E.aux_sym_4913 :=
  pull (fun i => e (.inr i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := aux_sym_1815 e z
    have := (aux_iff_lem_1557 h u v).1 b
    rw [aux_eq_lem_6504 h ch this.1 this.2, aux_eq_lem_14707, aux_eq_lem_14707]
    exact ⟨this.2, rfl⟩) m
theorem aux_mem_lem_499 (m : f ∈ E.aux_sym_4913) (b' : x' ∈ D'.X) : (fun x => f (aux_sym_5035 e x x')) ∈ D.aux_sym_4913 := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => aux_sym_5035 e ξ (D'.co D'.y₀ x'), d.comp (complex_deriv_lem_37.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (q _ ((aux_iff_lem_1557 h x x').2 ⟨b, b'⟩)).trans (congrArg φ (aux_eq_lem_6504 h ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (aux_sym_6938 h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨aux_sym_5035 e x x', (aux_iff_lem_1557 h x x').2 ⟨b, b'⟩, aux_eq_lem_6504 h ch b b'⟩
theorem aux_mem_lem_982 (m : f ∈ E.aux_sym_4913) (b : x ∈ D.X) : (fun x' => f (aux_sym_5035 e x x')) ∈ D'.aux_sym_4913 := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => aux_sym_5035 e (D.co D.y₀ x) ξ, d.comp (complex_deriv_lem_37.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (q _ ((aux_iff_lem_1557 h x x').2 ⟨b, b'⟩)).trans (congrArg φ (aux_eq_lem_6504 h ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (aux_sym_6938 h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨aux_sym_5035 e x x', (aux_iff_lem_1557 h x x').2 ⟨b, b'⟩, aux_eq_lem_6504 h ch b b'⟩
variable (lv : F.aux_sym_3085) {M k : ℕ} (h3 : 3 ∣ M) (m : E.AuxStruct153 M k f)
include lv h3 m
theorem complex_eq_lem_617 {γ δ} (g : γ ∈ D.aux_sym_5807 M) (g' : δ ∈ D'.aux_sym_5807 M) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (aux_sym_5035 e (aux_sym_47 γ x) (aux_sym_47 δ x')) = (D.aux_sym_9256 (aux_sym_7426 ℂ γ) x * D'.aux_sym_9256 (aux_sym_7426 ℂ δ) x') ^ k * f (aux_sym_5035 e x x') := by
  rw [← aux_eq_lem_1239, ← complex_eq_lem_499 h ch b b', ← aux_lem_32126]
  exact m.2 _ ((aux_iff_lem_81 h lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((aux_iff_lem_1557 h x x').2 ⟨b, b'⟩)
theorem aux_lem_24414 (cn : aux_sym_10665.auxDef_10560) (b' : x' ∈ D'.X) : D.AuxStruct153 M k fun x => f (aux_sym_5035 e x x') :=
  ⟨aux_mem_lem_499 h ch m.1 b', fun γ g x b => by
    have := complex_eq_lem_617 h ch lv h3 m g (one_mem _) b b'
    rwa [aux_sym_122.aux_sym_324, aux_eq_lem_9070, aux_sym_10665.P.aux_eq_lem_13875 cn b', mul_one] at this⟩
theorem aux_lem_877 (cn : aux_sym_10665.auxDef_10560) (b : x ∈ D.X) : D'.AuxStruct153 M k fun x' => f (aux_sym_5035 e x x') :=
  ⟨aux_mem_lem_982 h ch m.1 b, fun γ g x' b' => by
    have := complex_eq_lem_617 h ch lv h3 m (one_mem _) g b b'
    rwa [aux_sym_122.aux_sym_324, aux_eq_lem_9070, aux_sym_10665.P.aux_eq_lem_13875 cn b, one_mul] at this⟩
omit h ch lv h3 m

theorem aux_sym_9240 (ch : N.aux_sym_8136) (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) (base : auxDef_369) (aux_sym_1389 : auxDef_4396) : auxDef_3615 := by
  intro D D' E e h M κ κ' _ _ θ 𝒯 θ' h_step_53088 m0 aux_sym_9946 B B' W
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 aux_sym_9946
    obtain ⟨T, hT, rfl⟩ := (aux_sym_1389 E M _ Θ 𝒮 m0 aux_sym_9946 A W).2 cl
    obtain ⟨k, aux_sym_5270, aux_sym_4002⟩ := B.full
    obtain ⟨k', h_step_45392, h_step_11341⟩ := B'.full
    obtain ⟨l, -, aux_sym_9634⟩ := A.full
    have key : ∀ F ∈ T, ∀ p : κ × κ', ∃ G ∈ aux_sym_4243 (aux_sym_2838 e θ θ'), ∀ x ∈ D.X, ∀ x' ∈ D'.X, (F (aux_sym_5035 e x x') = 0 → G (aux_sym_5035 e x x') = 0) ∧
        (θ x p.1 ≠ 0 → θ' x' p.2 ≠ 0 → G (aux_sym_5035 e x x') = 0 → F (aux_sym_5035 e x x') = 0) := fun F hF p => by
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have aux_sym_4243 : E.AuxStruct153 M (l * (j * (k * k'))) fun u => eval (Θ u) (P ^ (k * k')) := (aux_sym_9634 _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩
      have f1 := aux_sym_4243
      have f2 := aux_sym_4243
      rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
      rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
      obtain ⟨N, Q, R, ho, q⟩ := aux_sym_4804.aux_sym_6831 D.X D'.X θ θ' (fun p q => eval (Θ (aux_sym_5035 e p q)) (P ^ (k * k'))) (l * j * k') (l * j * k)
        (fun q hq => (aux_sym_4002 _ _).1 (aux_lem_24414 h ch lv aux_sym_9946 f1 cn hq))
        fun p hp => (h_step_11341 _ _).1 (aux_lem_877 h ch lv aux_sym_9946 f2 cn hp)
      refine ⟨_, ⟨l * j * k' + l * j * k, ∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i),
        IsHomogeneous.sum _ _ _ fun i _ => (ho i).1.rename_isHomogeneous.mul (ho i).2.rename_isHomogeneous,
        fun _ => trivial, rfl⟩, fun x b x' b' => ?_⟩
      have : eval (aux_sym_2838 e θ θ' (aux_sym_5035 e x x')) (∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i)) =
          θ' x' p.2 ^ (l * j * k') * θ x p.1 ^ (l * j * k) * eval (Θ (aux_sym_5035 e x x')) P ^ (k * k') := by
        rw [← map_pow, show eval (Θ (aux_sym_5035 e x x')) (P ^ (k * k')) = _ from q x b x' b', map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_rename, eval_rename, show (aux_sym_2838 e θ θ' (aux_sym_5035 e x x') ∘ fun a => (a, p.2)) = θ' x' p.2 • θ x from
          funext fun a => (eq_of_complex_lem_867 θ θ' _).trans (mul_comm _ _), show (aux_sym_2838 e θ θ' (aux_sym_5035 e x x') ∘ fun a => (p.1, a)) = θ x p.1 • θ' x' from
          funext fun a => eq_of_complex_lem_867 θ θ' _, aux_sym_4804.aux_lem_5346 (ho i).1, aux_sym_4804.aux_lem_5346 (ho i).2]
        ring
      simp only [this]
      exact ⟨fun z => by rw [z, zero_pow (mul_pos aux_sym_5270 h_step_45392).ne', mul_zero], fun u v z =>
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 z).resolve_left (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)))⟩
    choose! G hG h_step_37178 using key
    refine ⟨{g | ∃ F ∈ T, ∃ p, g = G F p}, by rintro _ ⟨F, a, p, rfl⟩; exact hG F a p, Set.ext fun z => and_congr_right fun b => ?_⟩
    obtain ⟨x, x', rfl⟩ := aux_sym_1815 e z
    obtain ⟨c, c'⟩ := (aux_iff_lem_1557 h x x').1 b
    refine ⟨by rintro t _ ⟨F, a, p, rfl⟩; exact (h_step_37178 F a p x c x' c').1 (t F a), fun t F a => ?_⟩
    obtain ⟨i, u⟩ := Function.ne_iff.1 (B.model.ne x c)
    obtain ⟨i', u'⟩ := Function.ne_iff.1 (B'.model.ne x' c')
    exact (h_step_37178 F a (i, i') x c x' c').2 u u' (t _ ⟨F, a, _, rfl⟩)
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F a => ?_, rfl⟩, Set.Subset.antisymm ?_ (aux_sym_122.subset_of_subgroup_lem_4 _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT a
      refine mem_of_complex_lem_123 (s := aux_sym_2838 e θ θ') (fun p => ?_) P
      have u := mem_of_complex_lem_82 h ch (B.aux_sym_5811 p.1)
      have v := mem_of_complex_lem_200 h ch (B'.aux_sym_5811 p.2)
      exact aux_sym_10665.P.aux_sym_9876 ((aux_sym_10665.P.aux_sym_10006 E).mul_mem (x := fun z => θ (fun i => z (e (.inl i))) p.1)
        (y := fun z => θ' (fun i => z (e (.inr i))) p.2) u v) fun _ _ => rfl
    · rintro _ ⟨γ, g, z, ⟨b, t⟩, rfl⟩
      obtain ⟨α, a, β, a', rfl⟩ := (aux_iff_lem_81 h lv aux_sym_9946 γ).1 g
      obtain ⟨x, x', rfl⟩ := aux_sym_1815 e z
      obtain ⟨c, c'⟩ := (aux_iff_lem_1557 h x x').1 b
      have d := aux_sym_122.aux_sym_7798 (((lv D M).1 α).1 a).1 c
      have d' := aux_sym_122.aux_sym_7798 (((lv D' M).1 β).1 a').1 c'
      obtain ⟨s, -, hs⟩ := (B.sep x c _ d).2 ⟨α, a, rfl⟩
      obtain ⟨s', -, hs'⟩ := (B'.sep x' c' _ d').2 ⟨β, a', rfl⟩
      rw [aux_eq_lem_1239]
      refine ⟨(aux_iff_lem_1557 h _ _).2 ⟨d, d'⟩, fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have : aux_sym_2838 e θ θ' (aux_sym_5035 e (aux_sym_47 α x) (aux_sym_47 β x')) = (s * s') • aux_sym_2838 e θ θ' (aux_sym_5035 e x x') := funext fun p => by
        rw [Pi.smul_apply, eq_of_complex_lem_867, eq_of_complex_lem_867, hs, hs']
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [this, aux_sym_4804.aux_lem_5346 hP]
      exact mul_eq_zero_of_right _ (t _ hF)

end aux_sym_6671.aux_sym_2902.aux_sym_6279
