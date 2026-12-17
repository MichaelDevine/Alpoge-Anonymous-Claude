import Proofs.MvPolynomial.MvpolyPolyRingHomEq3
import Proofs.Derivation.DerivationMvpolyRingHomEq2

set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646.AuxNs4529

section
variable {N n a b e d r : ℕ} {A K J Ω : Type} [CommRing A] [Field K] {γ : aux_decl_973 N n a A}

theorem aux_decl_367 {I : Ideal (aux_sym_123 N A)} (can : AuxNs3658 n a b e I γ) {φ : A →+* K} {p : Fin N → K} (on : aux_sym_7508 I φ p) {w : Fin (n + 1) → Fin N → K}
    (hw : ∀ i, w i ∈ aux_decl_207 I φ p) : ∃ m : K, ∀ l S, m * eval₂ φ p (γ l S) = p l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det := by
  obtain ⟨v, c, -, sp, c0, h⟩ := can.2 K φ p on.1 on.2
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun K).1
    (show w i ∈ Submodule.span K (Set.range v) by rw [← SetLike.mem_coe, sp]; exact hw i)
  refine ⟨(Matrix.of M).det ^ a / c, fun l S => ?_⟩
  have q : ∀ t, (Matrix.of fun i j => w i (S t j)).det = (Matrix.of M).det * (Matrix.of fun i j => v i (S t j)).det := fun t => by
    rw [← Matrix.det_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, ← hM i, Finset.sum_apply]
  rw [h, Finset.prod_congr rfl fun t _ => q t, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  field_simp

variable [Fintype J] {G : J → aux_sym_123 N A}

theorem aux_lem_435 (o : AuxStruct3) (can : AuxNs3658 n a b e (gen G) γ) (l : Fin N) : ∃ (u : ℕ) (q : J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N) → aux_sym_123 N A),
    ∑ s, q s * Sum.elim G (fun s => γ s.1 s.2) s = (X l * 1) ^ u := by
  have : ∀ (K : Type) [Field K] (φ : A →+* K) x, aux_sym_7508 (gen (Sum.elim G fun s : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ s.1 s.2)) φ x →
      eval₂ φ x (1 : aux_sym_123 N A) = 0 := fun K _ φ x on => by
    have z := (((o.gen N A _ _).1 K φ x).1.1 on).2
    obtain ⟨v, c, li, -, c0, h⟩ := can.2 K φ x on.1 (((o.gen N A J G).1 K φ x).1.2 ⟨on.1, fun j => z (.inl j)⟩).2
    exact absurd ((o.fld_1941 N n a e A K γ φ x v).2.1 on.1 li c 0 h fun l S => (z (.inr (l, S))).trans (by ring)) c0
  obtain ⟨u, h⟩ := (o.sat N A _).2.2.2.2.1 1 this l
  exact ⟨u, Ideal.mem_span_range_iff_exists_fun.1 h⟩

theorem aux_lem_22044 (o : AuxStruct3) {B : Type} [CommRing B] (ι : A →+* B) (φ : B →+* K) (p w : Fin N → K) (h : w ∈ aux_decl_207 (gen (aux_sym_10091 ι G)) φ p) :
    w ∈ aux_decl_207 (gen G) (φ.comp ι) p := fun f hf => by
  have := h (map ι f) (by rw [((o.gen N A J G).2.2.2 B ι).1]; exact Ideal.mem_map_of_mem _ hf)
  simpa only [pderiv_map, eval₂_map] using this

theorem aux_sym_216 (o : AuxStruct3) (ha : 0 < a) (hG : ∀ q, (G q).IsHomogeneous d) (can : AuxNs3658 n a b e (gen G) γ) (j : A →+* K) (z : Fin r → Fin N → K)
    (υ : K) (l l' : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (on : ∀ i q, eval₂ j (z i) (G q) = 0)
    (int : ∀ O : ValuationSubring K, (∀ c, j c ∈ O) → (∀ i, z i (l' i) ≠ 0 ∧ ∀ q, z i q / z i (l' i) ∈ O) →
      υ ^ a * ∏ i, eval₂ j (z i) (aux_sym_9676 γ (l i) (S i)) / z i (l' i) ^ b ∈ O) {R : Ω → ℝ} {hR : ∀ ω, 1 ≤ R ω} (φ : Ω → A →+* ℂ)
    (hφ : ∀ c, (fun ω => φ ω c) ∈ aux_decl_11 R hR) (p : Ω → Fin r → Fin N → ℂ) (u : Ω → ℂ) (w : Ω → Fin r → Fin (n + 1) → Fin N → ℂ)
    (T : Ω → Subring (K × ℂ)) (hT : ∀ ω, aux_sym_2941 (T ω)) (aux_sym_3296 : ∀ ω c, (j c, φ ω c) ∈ T ω) (aux_sym_4952 : ∀ ω i q, (z i q, p ω i q) ∈ T ω)
    (aux_sym_5961 : ∀ ω, (υ, u ω) ∈ T ω) (p1 : ∀ ω i, p ω i (l i) = 1) (aux_sym_4537 : ∀ ω i q, ‖p ω i q‖ ≤ ‖p ω i (l' i)‖)
    (tg : ∀ ω i s, w ω i s ∈ aux_decl_207 (gen G) (φ ω) (p ω i))
    (aux_sym_2926 : ∀ ω i (S : Fin (n + 1) → Fin N), ‖(Matrix.of fun s t => w ω i s (S t)).det‖ ≤ ‖p ω i‖ ^ (n + 1)) :
    (fun ω => u ω * ∏ i, (Matrix.of fun s t => w ω i s ((Fin.cons (l i) (S i) : Fin (n + 1) → _) t)).det) ∈ aux_decl_11 R hR := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨h_step_36316⟩⟩
  · exact aux_lem_21190 fun ω => isEmptyElim ω
  have t0 : ∀ ω i, p ω i (l' i) ≠ 0 := fun ω i => norm_pos_iff.1 (one_pos.trans_le (by simpa only [p1, norm_one] using aux_sym_4537 ω i (l i)))
  have aux_sym_6713 : ∀ ω i q, eval₂ (φ ω) (p ω i) (G q) = 0 := fun ω i q => (hT ω).zero _ (by rw [← on i q]; exact aux_sym_911 (T ω) (aux_sym_3296 ω) (aux_sym_4952 ω i) (G q))
  choose m hm using fun ω i => aux_decl_367 can (((o.gen N A J G).1 ℂ (φ ω) (p ω i)).1.2 ⟨fun h => t0 ω i (congrFun h _), aux_sym_6713 ω i⟩) (tg ω i)
  have aux_sym_8407 : ∀ i q, (fun ω => p ω i q / p ω i (l' i)) ∈ aux_decl_11 R hR := fun i q => aux_lem_21190 fun ω => by
    rw [norm_div]
    exact div_le_one_of_le₀ (aux_sym_4537 ω i q) (norm_nonneg _)
  have h1 : (fun ω => u ω ^ a * ∏ i, eval₂ (φ ω) (p ω i) (aux_sym_9676 γ (l i) (S i)) / p ω i (l' i) ^ b) ∈ aux_decl_11 R hR :=
    mem_of_subring_complex_lem T hT (υ ^ a * ∏ i, eval₂ j (z i) (aux_sym_9676 γ (l i) (S i)) / z i (l' i) ^ b)
      (fun ω => (T ω).mul_mem ((T ω).pow_mem (aux_sym_5961 ω) a) (prod_mem_of_subring_lem _ fun i => (hT ω).aux_decl_448 (aux_sym_911 _ (aux_sym_3296 ω) (aux_sym_4952 ω i) _)
        (show (z i (l' i) ^ b, p ω i (l' i) ^ b) ∈ T ω from (T ω).pow_mem (aux_sym_4952 ω i (l' i)) b) (pow_ne_zero _ (t0 ω i))))
      fun O h => int O (fun c => h _ _ (hφ c) fun ω => aux_sym_3296 ω c) fun i =>
        ⟨(hT h_step_36316).aux_sym_82 (aux_sym_4952 h_step_36316 i _) (t0 h_step_36316 i), fun q => h _ _ (aux_sym_8407 i q) fun ω => (hT ω).aux_decl_448 (aux_sym_4952 ω i q) (aux_sym_4952 ω i _) (t0 ω i)⟩
  have h2 : ∀ i, (fun ω => m ω i * p ω i (l' i) ^ b) ∈ aux_decl_11 R hR := fun i => by
    obtain ⟨c, q, hq⟩ := aux_lem_435 o can (l' i)
    have : ∑ s, ((fun ω => eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i) (q s)) * fun ω => m ω i * p ω i (l' i) ^ b *
        eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i) (Sum.elim G (fun s => γ s.1 s.2) s)) ∈ aux_decl_11 R hR := by
      refine sum_mem fun s _ => mul_mem (eval_mem_of_mvpoly_ring_hom_lem_3 hφ (fun q => by simpa only [div_eq_inv_mul, Pi.smul_apply, smul_eq_mul] using aux_sym_8407 i q) _) (aux_lem_21190 fun ω => ?_)
      rcases s with s | ⟨l₁, S₁⟩
      · rw [Sum.elim_inl, aux_sym_4595 (hG s), aux_sym_6713]
        simp
      have v : m ω i * p ω i (l' i) ^ b * ((p ω i (l' i))⁻¹ ^ (e + a * (n + 1) + b) * eval₂ (φ ω) (p ω i) (γ l₁ S₁)) =
          m ω i * eval₂ (φ ω) (p ω i) (γ l₁ S₁) / p ω i (l' i) ^ (e + a * (n + 1)) := by
        have := t0 ω i
        rw [pow_add _ _ b, inv_pow, inv_pow]
        field_simp
      rw [Sum.elim_inr, aux_sym_4595 (can.1 l₁ S₁), v, hm, norm_div, norm_mul, norm_pow, norm_pow, norm_prod, pow_add]
      refine div_le_one_of_le₀ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (aux_sym_4537 ω i l₁) _) ?_ (by positivity) (by positivity)) (by positivity)
      calc _ ≤ ∏ _t : Fin a, ‖p ω i (l' i)‖ ^ (n + 1) := by
            gcongr with t
            exact (aux_sym_2926 ω i _).trans (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (aux_sym_4537 ω i)) _)
        _ = _ := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    convert this using 1
    funext ω
    have v := congrArg (eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i)) hq
    rw [eval₂_sum, eval₂_pow, mul_one, eval₂_X, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (t0 ω i), one_pow] at v
    rw [Finset.sum_apply]
    refine (mul_one _).symm.trans ?_
    rw [← v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Pi.mul_apply, eval₂_mul]; ring
  refine aux_lem_27992 ha ?_
  convert mul_mem h1 (prod_mem fun i (_ : i ∈ Finset.univ) => h2 i) using 1
  funext ω
  rw [Pi.mul_apply, Finset.prod_apply, mul_pow, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have v := hm ω i (l i) fun _ => Fin.cons (l i) (S i)
  rw [p1, one_pow, one_mul, Finset.prod_const, Finset.card_fin] at v
  have := t0 ω i
  rw [← v, aux_sym_9676]
  field_simp

end

section
variable (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : AuxNs38} {m : ℕ}
  (y : Fin m → A) (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A)

structure AuxNs2746 (β : Fin σ.q) (l' : Fin σ.r → Fin σ.N) where
  φ : A →ₐ[k] ℂ
  R : ℝ
  x : Fin σ.N' → ℂ
  w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ
  h1 : 1 ≤ R
  h2 : ∀ i, ‖φ (y i)‖ ≤ R
  h3 : aux_sym_7508 (gen G') (φ : A →+* ℂ) x
  h4 : eval₂ (φ : A →+* ℂ) x (P.h β) ≠ 0
  h5 : ∀ i, (∀ a, w i a ∈ aux_decl_207 (gen G) (φ : A →+* ℂ) (P.aux_sym_283 (φ : A →+* ℂ) β x i)) ∧ ∀ S : Fin (σ.n + 1) → Fin σ.N,
    ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖P.aux_sym_283 (φ : A →+* ℂ) β x i‖ ^ (σ.n + 1)
  aux_sym_10106 : ∀ i q, ‖P.aux_sym_283 (φ : A →+* ℂ) β x i q‖ ≤ ‖P.aux_sym_283 (φ : A →+* ℂ) β x i (l' i)‖

theorem of_matrix_det_lem_50 (h : ∀ β l', (fun s : AuxNs2746 k y G G' P β l' => eval₂ (s.φ : A →+* ℂ) s.x (P.u β) / eval₂ (s.φ : A →+* ℂ) s.x (P.h β) *
    ∏ i, (Matrix.of fun a b => s.w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det) ∈ aux_decl_11 (·.R) (·.h1)) : complexNormDef_36 k y G G' P := by
  choose B c p h using h
  refine ⟨∑ s : Fin σ.q × (Fin σ.r → Fin σ.N), B s.1 s.2, ∑ s : Fin σ.q × (Fin σ.r → Fin σ.N), c s.1 s.2, fun φ R h1 h2 x h3 β h4 w h5 => ?_⟩
  choose l' hl using fun i => (haveI : Nonempty (Fin σ.N) := ⟨σ.l β i⟩; Finite.exists_max fun q => ‖P.aux_sym_283 (φ : A →+* ℂ) β x i q‖)
  exact (h β l' ⟨φ, R, x, w, h1, h2, h3, h4, h5, hl⟩).trans (mul_le_mul
    (Finset.single_le_sum (f := fun s : Fin σ.q × (Fin σ.r → Fin σ.N) => B s.1 s.2) (fun s _ => p _ _) (Finset.mem_univ (β, l')))
    (pow_le_pow_right₀ h1 (Finset.single_le_sum (f := fun s : Fin σ.q × (Fin σ.r → Fin σ.N) => c s.1 s.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (β, l'))))
    (pow_nonneg (zero_le_one.trans h1) _) (Finset.sum_nonneg fun s _ => p _ _))

end

theorem of_derivation_mvpoly_lem_4 (o : AuxStruct3) (aux_sym_7754 : AuxNs5088) {σ : AuxNs38} {k E L A J J' : Type} [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [IsScalarTower k E L] [CommRing A] [IsDomain A] [Algebra k A] [Fintype J] [Fintype J'] {a b c d e m κ p : ℕ} {τ : Fin p → E} {y : Fin m → E}
    {A₀ : Subalgebra k E} {G : J → aux_sym_123 σ.N A₀} {γ : aux_decl_973 σ.N σ.n a E} {γ₀ : aux_decl_973 σ.N σ.n a A₀} {l₀ : Fin σ.N} {S₀ : Fin σ.n → Fin σ.N}
    {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L} {v : A →+* E} {G' : J' → aux_sym_123 σ.N' A}
    {P : AuxNs4935 σ A} {y₁ : Fin m → A} {ι : A₀ →+* A} (ha : 0 < a) (g : A₀ = Algebra.adjoin k (Set.range y))
    (hγ : ∀ l S, map (A₀.val : A₀ →+* E) (γ₀ l S) = γ l S) (hom : ∀ s, (G s).IsHomogeneous d) (can : AuxNs3658 σ.n a b e (gen G) γ₀)
    (aux_sym_5421 : IntermediateFieldDerivationAlgHomStruct b κ τ y (aux_sym_10091 (A₀.val : A₀ →+* E) G) γ l₀ S₀ x D ω) (pa : IntermediateFieldDerivationMatrixStruct b (aux_sym_10091 v G') (P.aux_sym_10091 v) γ l₀ S₀ x D ω z)
    (inj : Function.Injective v) (aux_sym_10448 : ringHomEvalDef_3 c G') (cp : v.comp ι = A₀.val) (hF : ∀ c, ∃ F : MvPolynomial (Fin m) k, ι c = aeval y₁ F) :
    complexNormDef_36 k y₁ (aux_sym_10091 ι G) G' P := by
  refine of_matrix_det_lem_50 k y₁ _ G' P fun β l' => ?_
  obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := aux_eq_lem_4876 pa inj β
  have H := fun s : AuxNs2746 k y₁ (aux_sym_10091 ι G) G' P β l' => eval_eq_zero_of_ring_hom_alg_hom_lem pa aux_sym_7754 inj aux_sym_10448 _ _ s.h3
  refine aux_sym_216 (Ω := AuxNs2746 k y₁ (aux_sym_10091 ι G) G' P β l') o ha hom can ((algebraMap E L).comp (A₀.val : A₀ →+* E)) (fun i => (x i (σ.l β i))⁻¹ • x i)
    (eval₂ ((algebraMap E L).comp v) z (P.u β) / eval₂ ((algebraMap E L).comp v) z (P.h β)) (σ.l β) l' (σ.S β) (fun i s => ?_) (fun O hc hx => ?_)
    (fun s => (s.φ : A →+* ℂ).comp ι) (fun c => ?_) (fun s => P.aux_sym_283 (s.φ : A →+* ℂ) β s.x)
    (fun s => eval₂ (s.φ : A →+* ℂ) s.x (P.u β) / eval₂ (s.φ : A →+* ℂ) s.x (P.h β)) (fun s => s.w)
    (fun s => aux_sym_4111 ((algebraMap E L).comp v) (s.φ : A →+* ℂ) z s.x) (fun s => aux_lem_20634 (H s)) (fun s c => ?_) (fun s i t => ?_)
    (fun s => eval_mem_of_mvpoly_lem_3 (H s) aux_sym_1112 m1 s.h4) (fun s i => ?_) (fun s => s.aux_sym_10106) (fun s i t => aux_lem_22044 o ι _ _ _ ((s.h5 i).1 t)) fun s i => (s.h5 i).2
  · rw [aux_sym_4595 (hom s), ← eval₂_map]
    exact mul_eq_zero_of_right _ ((aux_sym_5421.on i).1.2 _ (Ideal.subset_span ⟨s, rfl⟩))
  · rw [alg_hom_aeval_of_ring_hom_lem pa hγ β l' fun i => (hx i).1]
    exact aeval_prod_mem_of_derivation_lem aux_sym_5421 g _ l' O hc hx
  · obtain ⟨F, hF⟩ := hF c
    refine aux_lem_1040 (eval_mem_of_mvpoly_ring_hom_lem_3 (φ := fun _ => algebraMap k ℂ) (fun c => aux_lem_17834 _) (fun i => mem_of_norm_lem_13 fun s : AuxNs2746 k y₁ (aux_sym_10091 ι G) G' P β l' => s.h2 i) F) fun s => le_of_eq ?_
    rw [RingHom.comp_apply, hF, ← aeval_def, ← comp_aeval_apply]
    rfl
  · rw [← cp]
    exact aux_mem_lem_35 (ι c)
  · rw [alg_hom_eval_lem pa]
    exact eval_mem_of_mvpoly_lem_3 (H s) ((aux_sym_9946 i).2 t) m1 s.h4
  · rw [AuxNs4935.aux_sym_283, (aux_sym_9946 i).1]
    exact div_self s.h4

end aux_sym_7646.AuxNs4529

namespace aux_sym_7646
open AuxNs4529

theorem aux_lem_27801 : AuxStruct3 → AuxNs5088 → auxDef_6296 := by
  intro o aux_sym_7754 k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A₀ G G₀ γ γ₀ l₀ S₀ x D ω ha _ aux_sym_5923 hG hγ hom can aux_sym_5421 N' d' q e' q' l S G' P z pa
  obtain ⟨T, fin, hT⟩ := o.fld_2355 N' (r * n) d' 0 0 E (Fin q') G' pa.aux_sym_425
  refine ⟨T, fin, fun A τ₁ y₁ G₁ aux_sym_3778 P₁ _ aux_sym_9778 _ hy e1 e2 aux_sym_7858 => ?_⟩
  have inj : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have inj₀ : Function.Injective (A₀.val : A₀ →+* E) := Subtype.val_injective
  have aux_sym_10448 := (hT A A.val aux_sym_3778 inj (fun t h => ⟨⟨t, aux_sym_9778 h⟩, rfl⟩) e2).2.1
  obtain ⟨ι, cp, hF⟩ := aux_sym_362 aux_sym_5923.gen hy
  have aux_sym_755 : aux_sym_10091 ι G₀ = G₁ := funext fun s => map_injective _ inj (by rw [aux_sym_10091, map_map, cp]; exact (congrFun hG s).trans (congrFun e1 s).symm)
  subst e2 aux_sym_7858 hG aux_sym_755
  exact of_derivation_mvpoly_lem_4 (σ := ⟨N, n, d, N', d', r, q, e', l, S⟩) o aux_sym_7754 ha aux_sym_5923.gen hγ (fun s => IsHomogeneous.of_map inj₀ (hom s)) can aux_sym_5421 pa inj aux_sym_10448 cp hF

end aux_sym_7646
