import Proofs.Matrix.MatrixSubmoduleSubgroupEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_3159
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5701 aux_sym_3254 AuxNs235 auxDef_9)
variable {D : AuxStruct54} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : aux_sym_360 p} {y : aux_sym_3583 D.n ℝ}
  {f f' : T.R}

theorem aux_lem_16902 {h h' : MvPolynomial (Fin (C.r 3)) v.V} (d : h'.IsHomogeneous j) (a : aux_sym_3254 v C h y) (b : aux_sym_3254 v C h' y) : aux_sym_3254 v C (h * h') y := by
  obtain ⟨i, a, u⟩ := a
  obtain ⟨i', b, u'⟩ := b
  have s : ∀ (ξ : _ → ℂ) (c : ℂ), MvPolynomial.aeval (fun i => ξ i * c) h' = MvPolynomial.aeval ξ h' * c ^ j := fun ξ c => by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s k => ?_
    rw [← d (MvPolynomial.mem_support_iff.1 k)]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_assoc]
  have e : v.V.valuation (C.θ 3 y i' / C.θ 3 y i) = 1 := ((v.V.valuation_le_one_iff _).2 (a.2.2.1 i')).antisymm
    ((inv_le_one₀ (v.V.valuation.pos_iff.2 (div_ne_zero b.2.1 a.2.1))).1 (by
      rw [← map_inv₀, inv_div]; exact (v.V.valuation_le_one_iff _).2 (b.2.2.1 i)))
  refine ⟨i, a, ?_⟩
  rw [map_mul, map_mul, u, one_mul, funext fun j => (div_mul_div_cancel₀ (a := C.θ 3 y j) (c := C.θ 3 y i) b.2.1).symm, s, map_mul, u', map_pow, e,
    one_pow, one_mul]
theorem aux_sym_10587 (aux_sym_1028 : ∀ x, auxDef_8790 v C (o.pr x) ↔ ∃ t : ℂˣ, m.aux_sym_3628 v.V (t • x)) (K : aux_sym_7328 m v.V Δ) (aux_sym_3843 : m.aux_sym_3628 v.V x) (aux_sym_10513 : m.AuxNs243 aux_sym_4014 x) {O}
    (h : aux_decl_1001 v o m A O) (a : y ∈ O) (i : auxDef_8790 v C y) : ∃ z j, ∃ f ∈ m.B v.V A, m.aux_sym_3628 v.V z ∧ o.pr z = y ∧ T.aux_sym_235 j f ∧ v.V.valuation (T.ev z f) = 1 ∧
      ∀ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 → aux_sym_79 (o.mat η) (o.pr x) ∈ O := by
  obtain ⟨z, rfl⟩ := o.im.1.ge i.choose_spec.1
  obtain ⟨t, P⟩ := (aux_sym_1028 z).1 i
  obtain ⟨j, f, b, d, u, k⟩ := h _ P ((eq_of_complex_lem_887 t z).symm ▸ a)
  exact ⟨_, j, f, b, P, eq_of_complex_lem_887 t z, d, u, fun η e w => o.eqv η x ▸ k _ (((K η e).1.2 x).2 aux_sym_3843)
    (fun i => by rw [← inv_inv η, ← aux_eq_lem_303]; exact aux_sym_138 aux_sym_10513 _) w⟩
theorem aux_sym_7754 (K : aux_sym_7328 m v.V Δ) (aux_sym_3843 : m.aux_sym_3628 v.V x) (b : f ∈ m.B v.V A) (b' : f' ∈ m.B v.V A) (d : T.aux_sym_235 j f) (d' : T.aux_sym_235 j' f')
    (h : ¬ AuxNs6466 v.V Δ x (f * f')) : ∃ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 ∧ v.V.valuation (T.ev (η • x) f') = 1 := by
  by_contra! k
  refine h fun η e t u => ?_
  have P := ((K η e).1.2 x).2 aux_sym_3843
  have l := (v.V.valuation_le_one_iff _).2 (aux_mem_lem_769 P b)
  have l' := (v.V.valuation_le_one_iff _).2 (aux_mem_lem_769 P b')
  rw [aux_eq_lem_9302 (aux_lem_10103 d d') u, map_mul, map_mul]
  exact l.eq_or_lt.elim (fun a => mul_lt_one_of_nonneg_of_lt_one_right l zero_le (l'.lt_of_ne (k η e a)))
    fun a => mul_lt_one_of_nonneg_of_lt_one_left zero_le a l'

theorem aux_sym_3463 (lv : F.aux_sym_3085) : auxDef_10593 := by
  intro aux_sym_9439 aux_sym_1704 aux_sym_7513 aux_sym_7048 aux_sym_8217 aux_sym_2103 aux_sym_1168 aux_sym_2311 aux_sym_5387 aux_sym_6972 h_step_39325 aux_sym_9957 S al D c 𝔱 aux_sym_8675 n n0
  have M0 : 0 < 3 * n := by omega
  have aux_sym_7414 := dvd_mul_right 3 n
  obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 (S.C D) M0 aux_sym_7414
  obtain ⟨x, rfl, aux_sym_10513⟩ := (aux_sym_2103 _ _ _ _ o m M0 aux_sym_7414 is).1 _ (aux_sym_1168 D c 𝔱 aux_sym_8675).1
  obtain ⟨I, -⟩ := m.aux_sym_8220 x
  have := (aux_sym_1168 D _ 𝔱 aux_sym_8675).2.1.to_subtype
  refine of_prime_lem_42 (aux_lem_18178 (aux_sym_6972 S al D _ 𝔱 _ T o m aux_sym_8675 M0 aux_sym_7414 is) (h_step_39325 S al D _ 𝔱 _ T o m aux_sym_8675 M0 aux_sym_7414 is)) fun r _ hr ⟨aux_sym_4565, den⟩ => ?_
  choose W _ _ _ aux_sym_4565 using fun U : {U | finrankDef_2 (o.pr x) 𝔱 U} => aux_sym_4565 U U.2 x rfl aux_sym_10513 I
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_25320 aux_sym_4565) (aux_lem_18178 den (mem_of_prime_lem_49 aux_sym_5387 al M0 aux_sym_7414 is hr))) (aux_lem_18178 (aux_lem_18178 (aux_lem_27277 (aux_sym_2103 _ _ _ _ o m M0 aux_sym_7414 is).2)
    (aux_lem_27277 (aux_sym_2311 _ _ _ _ o m M0 aux_sym_7414 is).2.1)) (aux_lem_18178 (aux_sym_9957 S al D _ 𝔱 _ T o m aux_sym_8675 M0 aux_sym_7414 is) (aux_lem_13102 ((aux_sym_1704 T m m).2 x aux_sym_10513)))))
    fun p v hp ⟨⟨aux_sym_4565, den, K⟩, ⟨⟨G, aux_sym_1028, op, _, op'⟩, aux_sym_6360⟩, aux_sym_4369, aux_sym_3843⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (aux_sym_2311 _ _ _ _ o m M0 aux_sym_7414 is).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl aux_sym_3843
  have top : ∀ η ∈ Δ, auxDef_8318 r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.aux_eq_zero_lem_300 D.mem (ext_iff_mulVec.2 fun z => by rw [L.aux_eq_lem_10312, L.aux_iff_lem_1823.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : aux_sym_5046 D.n ℚ → Prop}, (∃ α, auxDef_8318 r (3 * n) U α ∧ Q α) → ∃ j α, aux_sym_10430 D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.aux_iff_lem_1823.2 fun x k => by rw [L.aux_eq_lem_10312, h x k, neg_zero]), e⟩
  have two : ∀ U, finrankDef_2 (o.pr x) 𝔱 U → ∀ A, AuxNs34 m A → m.aux_sym_9612 v.V A → ∀ O O', aux_decl_1001 v o m A O → aux_decl_1001 v o m A O' → (∃ y ∈ D.aux_sym_179 U (o.pr x), y ∈ O) →
      (∃ y ∈ D.aux_sym_179 U (o.pr x), y ∈ O') → ∃ α, auxDef_8318 r (3 * n) U α ∧ aux_sym_79 α (o.pr x) ∈ O ∧ aux_sym_79 α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (aux_sym_2311 _ _ _ _ o m M0 aux_sym_7414 is).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := aux_sym_10587 aux_sym_1028 K aux_sym_3843 aux_sym_10513 h a ((aux_sym_4565 ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := aux_sym_10587 aux_sym_1028 K aux_sym_3843 aux_sym_10513 h' a' ((aux_sym_4565 ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := aux_sym_7754 K aux_sym_3843 b b' d d' fun t => by
      have i := (aux_sym_7513 T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (aux_sym_4565 ⟨U, rk⟩).2 Δ j j' g f (aux_lem_2089 bot_le b) f' (aux_lem_2089 bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (aux_sym_4565 ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := aux_sym_10587 aux_sym_1028 K₀ aux_sym_3843 aux_sym_10513 (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := aux_sym_10587 aux_sym_1028 K₀ aux_sym_3843 aux_sym_10513 (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := aux_sym_7754 K₀ aux_sym_3843 b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.aux_sym_3628 v.V z → ⟨f, (aux_sym_7048 T m _ p G).1.le b⟩ ∈ m.aux_sym_251 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (aux_sym_8217 T m _ p G).1 f (aux_lem_2089 bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, aux_sym_1573⟩ := G.2
      exact (aux_sym_1573.aux_sym_9431.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, aux_lem_16902 d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := aux_sym_6360 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, aux_decl_1001 v o m m.Γ O → aux_decl_1001 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (aux_lem_2089 l.2.1)
    exact (two U rk A l (aux_sym_4369 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, aux_lem_16902 d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := aux_sym_6360 M 0 cp
  have E := aux_sym_4369 M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := aux_sym_10587 aux_sym_1028 K₀ aux_sym_3843 aux_sym_10513 (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := aux_sym_7754 K₀ aux_sym_3843 b b c c fun t => by
      have b := aux_lem_2089 bot_le (mul_mem b b)
      have := (aux_sym_8217 T m _ p G).1 _ b (((aux_sym_8217 T m _ p G).2 Δ x K₀ (aux_sym_2097 lv is g) aux_sym_3843 den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩

end aux_sym_6671.aux_sym_3000.aux_sym_3159
