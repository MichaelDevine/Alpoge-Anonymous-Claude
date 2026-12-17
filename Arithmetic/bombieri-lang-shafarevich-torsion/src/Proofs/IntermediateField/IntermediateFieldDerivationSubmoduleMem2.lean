import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs4367
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set
variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}
  {D' : τ ⊕ κ → Derivation k R R}

theorem aux_sym_6827 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (rel : aux_sym_9017.auxDef_3761) (pow : aux_sym_9017.auxDef_12860) (diag : aux_sym_9017.ringHomAlgHomComapDef_2) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (h_step_24963 : AuxStruct153 t D₀) (aux_sym_10732 : AuxStruct153 y D) (aux_sym_3431 : AuxNs360 Ω R) (gt : auxDef_13048 Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : aux_sym_2744 k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (aux_sym_8463 : IsTranscendenceBasis k u) (aux_sym_8248 : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : AuxNs216 ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    (good : aux_sym_8606 k t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀ ∨ p = 1 ∧ AuxNs2909 O (algebraMap Ω R (u i₀))) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (aux_sym_7980 D₀ u) * aux_sym_7980 D w ^ (n + 1)) ^ m) ∈ O := by
  have := aux_sym_7755 k Ω
  obtain ⟨aux_sym_574, aux_sym_4002⟩ := aux_sym_53 aux_sym_7649 h_step_24963.fg aux_sym_8463
  obtain ⟨aux_sym_6867, aux_sym_7538⟩ := aux_sym_53 aux_sym_7649 aux_sym_10732.fg aux_sym_8248
  have aux_sym_3336 := (aux_sym_9735 aux_sym_7649 h_step_24963 aux_sym_4002).1
  have aux_sym_7167 := (aux_sym_9735 aux_sym_7649 aux_sym_10732 aux_sym_7538).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R aux_sym_10732.fg aux_sym_3431 L _ ι P
  have aux_sym_3939 := AuxNs15.trans h_step_24963.fg fL
  obtain ⟨E, aux_sym_9634⟩ := aux_sym_53 aux_sym_7649 fL (tb κ y aux_sym_10732.tb)
  obtain ⟨aux_sym_8582, aux_sym_9992⟩ := aux_sym_53 aux_sym_7649 aux_sym_3939 (alg_hom_lem_93 h_step_24963.tb aux_sym_9634.tb)
  obtain ⟨D₁, f₁⟩ := aux_sym_53 aux_sym_7649 aux_sym_3939 (alg_hom_lem_93 aux_sym_8463 (tb κ w aux_sym_8248))
  obtain ⟨d1, d2⟩ := diag k Ω R τ κ u w aux_sym_6867 h_step_24963.fg aux_sym_8463 aux_sym_7538 aux_sym_3431 gt O i₀ hd n L ι P
  have e := aux_sym_9828 (fun _ => AlgHom.id Ω R) a φ p β (aux_sym_7980 D₀ u) (aux_sym_7980 D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' h_step_27837 => ?_
  obtain ⟨aux_sym_8177, -, -, -, le, -⟩ := aux_sym_1466 k L aux_sym_3939 _ O' _ _ h_step_27837.1
  obtain ⟨x, hx, q⟩ := good aux_sym_8582 aux_sym_9992 O' aux_sym_8177
  have hb := le_of_ring_hom_comap_lem_2 (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← h_step_27837.2 0]
    simp) hβ
  have aux_sym_3389 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((aux_lt_lem_574 _ _).trans_le hb)
  have hx1 : O'.valuation (aux_sym_7980 D₁ x * algebraMap Ω L p) ≤ 1 := by
    rcases hp with rfl | ⟨rfl, un⟩
    · exact ((le D₁ f₁ x).2 hx).le
    · rw [map_one, mul_one]
      exact aux_sym_6832 x fun _ => Finset.prod_le_one' fun _ _ => (O'.valuation_le_one_iff _).2 (d2 un O' h_step_27837 D₁ f₁ _ _ trivial (hx _))
  rw [(aux_sym_9735 aux_sym_7649 aux_sym_9992 f₁).2 x, aux_sym_7739 rel h_step_24963 aux_sym_9634 aux_sym_9992, aux_sym_9569 aux_sym_10732 ι aux_sym_9634] at q
  rw [aux_sym_9828, aux_iff_lem_249 _ (mul_ne_zero (pow_ne_zero _ aux_sym_3389) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 aux_sym_3336)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 aux_sym_7167)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (mul_le_mul' (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) le_rfl).trans ?_
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_assoc, map_mul]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_of_le_one_right' hx1) m)

theorem aux_sym_7754 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_9394 : aux_sym_9017.cardDef_144) (rel : aux_sym_9017.auxDef_3761) (aux_sym_7269 : aux_sym_9017.auxDef_10264) (pow : aux_sym_9017.auxDef_12860) (aux_sym_4855 : aux_sym_9017.algHomComapDef_14) (diag : aux_sym_9017.ringHomAlgHomComapDef_2)
    (wp : prodDef_3 k) (h_step_24963 : AuxStruct153 t D₀) (aux_sym_10732 : AuxStruct153 y D) (aux_sym_3431 : AuxNs360 Ω R) (gt : auxDef_13048 Ω R) (g₀ : auxDef_13048 k Ω)
    (f' : AuxStruct153 (Sum.elim (algebraMap Ω R ∘ t) y) D') {ι' : Type} [Fintype ι'] (b' : ι' → Ω) (N : ℕ) :
    ∃ M, ∃ G ≠ 0, AuxStruct77 D' M (fun O => (ht (algebraMap Ω R ∘ b') O ^ N)⁻¹) G := by
  have := aux_sym_7755 k Ω
  obtain ⟨m, m0, c, l, r, b, ψ, hψ, H⟩ := wp Ω R τ κ t y D h_step_24963.fg h_step_24963.tb aux_sym_10732 aux_sym_3431 gt
  obtain ⟨m₁, m1, s, s0, hs⟩ := (aux_sym_7269 k Ω h_step_24963.fg τ t D₀ h_step_24963 _ (Sum.elim b b')).1 g₀
  obtain ⟨n, hn⟩ : ∃ n, c * m₁ + N ≤ (n + 1) * m := ⟨_, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ m0)⟩
  obtain ⟨L, _, _, ι, P⟩ := pow.1 Ω R aux_sym_10732.fg (Fin (n + 1 + 1))
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨m₁ * ((n + 1 + 1) * m), _, mul_ne_zero (pow_ne_zero m₁ ne) (pow_ne_zero ((n + 1) * m) ((map_ne_zero (algebraMap Ω R)).2 s0)), fun O aux_sym_8177 => ?_⟩
  obtain ⟨β, -, aux_sym_3389, eβ⟩ := aux_ne_zero_lem_662 (Sum.elim b b') (O.comap (algebraMap Ω R))
  have aux_sym_8407 : algebraMap Ω R β ≠ 0 := (map_ne_zero _).2 aux_sym_3389
  have hb : ht (algebraMap Ω R ∘ b') O ≤ O.valuation (algebraMap Ω R β) :=
    le_of_ring_hom_comap_lem_2 _ rfl ((aux_lem_31587 (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)).trans eβ.ge)
  refine aux_lem_24227 (β := algebraMap Ω R β ^ N) ?_ (pow_pos (aux_lt_lem_574 _ _) _) ((pow_le_pow_left' hb N).trans_eq (map_pow _ _ _).symm)
  rcases aux_sym_9242 k R f'.fg _ _ D' f' O aux_sym_8177 with h | ⟨v, i, aux_sym_6589, -⟩
  · exact aux_lem_7581 h (by positivity) _
  rcases aux_sym_4855 k Ω R f'.fg τ κ t v O i h_step_24963.tb aux_sym_6589 with o | ⟨u, w, i₀, hd, hd₀, h_step_23182, aux_sym_8248⟩
  · have h_step_3125 : aux_sym_10287 Ω O := ⟨aux_sym_8177.1, o⟩
    refine ((aux_sym_1168 rel aux_sym_10732 f').2 O h_step_3125 _ _ _).2 ?_
    have h : ∑ J, a J • ∏ i, ψ (J i) ∈ submoduleDef_60 D ((n + 1 + 1) * m) 1 Ω o := sum_mem fun J _ => smul_mem _ _ (show aux_sym_6738 D O _ _ 1 by
      simpa using sum_prod_mem_of_finset_lem_35 Finset.univ (m := fun _ => m) (γ := fun _ => 1) fun i _ => hψ (J i) O h_step_3125)
    rw [mul_assoc, mul_comm (_ ^ m₁), ← map_pow, ← map_pow, ← map_mul]
    exact (aux_sym_6738.pow h m₁).smul (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (o _))
  obtain ⟨aux_sym_574, aux_sym_4002⟩ := aux_sym_53 aux_sym_7649 h_step_24963.fg hd₀.1
  obtain ⟨aux_sym_6867, aux_sym_7538⟩ := aux_sym_53 aux_sym_7649 aux_sym_10732.fg aux_sym_8248
  have aux_sym_3336 := (aux_sym_9735 aux_sym_7649 h_step_24963 aux_sym_4002).1
  have h_step_105 : algebraMap Ω R (aux_sym_7980 D₀ u) ≠ 0 := (map_ne_zero _).2 aux_sym_3336
  have aux_sym_7167 := (aux_sym_9735 aux_sym_7649 aux_sym_10732 aux_sym_7538).1
  have h_step_50680 := (aux_sym_1466 k Ω h_step_24963.fg τ _ u i₀ hd₀).1
  have h2 : algebraMap Ω R β * algebraMap Ω R s / algebraMap Ω R (aux_sym_7980 D₀ u) ^ m₁ ∈ O := by
    have := ((aux_sym_9394 k Ω h_step_24963.fg τ t D₀ h_step_24963 _ h_step_50680).2.1 u i₀ m₁ s _ hd₀ h_step_23182).1 (hs _ h_step_50680)
    rw [le_inv_mul_iff₀ (aux_lt_lem_574 _ _), ← eβ, ← map_pow, ← map_mul] at this
    simpa only [map_mul, map_pow, aux_iff_lem_249 _ (pow_ne_zero m₁ h_step_105)] using aux_decl_411 (algebraMap Ω R) rfl this
  have h4 : 1 / algebraMap Ω R β ∈ O := (aux_iff_lem_249 _ aux_sym_8407).2 ((map_one _).trans_le ((aux_le_lem_338 _ _).trans hb))
  have h1 := fun p => aux_sym_6827 aux_sym_7649 aux_sym_1466 rel pow diag h_step_24963 aux_sym_10732 aux_sym_3431 gt hd hd₀.1 aux_sym_8248 P good (β := β) (p := p)
    ((aux_lem_31587 (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)).trans eβ.ge)
  have e := aux_sym_7739 rel h_step_24963 aux_sym_10732 f' u w
  by_cases un : AuxNs2909 O (algebraMap Ω R (u i₀))
  · have aux_sym_4775 := mul_ne_zero h_step_105 aux_sym_7167
    refine aux_sym_4421 (aux_sym_1466 k R f'.fg _ O _ _ hd).2.1 (e ▸ aux_sym_4775) (aux_sym_1193 O aux_sym_8407 (by simp) h_step_105 aux_sym_7167 (e ▸ aux_sym_4775) (h1 1 (.inr ⟨rfl, un⟩)) h2 ?_ h4 hn)
    rw [e, map_one, mul_one, div_self (pow_ne_zero _ aux_sym_4775)]
    exact O.one_mem
  · obtain ⟨u', p, q, h3⟩ := aux_sym_5212 aux_sym_7649 aux_sym_1466 f' hd un n
    exact aux_sym_4421 p q (aux_sym_1193 O aux_sym_8407 (hd.1.1.ne_zero (.inl i₀)) h_step_105 aux_sym_7167 q (h1 _ (.inl rfl)) h2 (e ▸ h3) h4 hn)

theorem aux_sym_62 (model : aux_sym_9017.auxDef_11663) (init : aux_sym_9017.cardProdDef) (h_step_24963 : AuxStruct153 t D₀) (aux_sym_10732 : AuxStruct153 y D) (aux_sym_3431 : AuxNs360 Ω R) (gt : auxDef_13048 Ω R)
    (f' : AuxStruct153 (Sum.elim (algebraMap Ω R ∘ t) y) D') : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → Ω) (e c : ℕ) (θ : R), 0 < e ∧ θ ≠ 0 ∧ range t ⊆ range b' ∧
      ∀ f ∈ insert 1 (range y), AuxStruct77 D' e (fun O => ht (algebraMap Ω R ∘ b') O ^ c) (θ * f) := by
  have := aux_sym_7755 k Ω
  obtain ⟨M, x, θ, e, N, aux_sym_5355⟩ := model Ω R aux_sym_10732.fg κ y D aux_sym_10732 gt
  obtain ⟨l, b, n, g, hg, tb, H⟩ := init k Ω R τ κ t y D h_step_24963.fg h_step_24963.tb aux_sym_10732 aux_sym_3431 gt M x θ e N aux_sym_5355 1 0 (by simp) _ le_rfl
  obtain ⟨c, hc⟩ := H Unit
  have P : AuxNs216 fun _ : Unit => AlgHom.id Ω R :=
    ⟨top_unique fun a _ => le_iSup (fun _ : Unit => (AlgHom.id Ω R).fieldRange) () (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩), by simp⟩
  have hx : ∀ j, ∃ a : Fin n → Ω, ∑ i, a i • g i = θ * x j := fun j => (mem_span_range_iff_exists_fun Ω).1 (show _ ∈ aux_sym_251 Ω g by
    rw [hg, aux_sym_5458, pow_one, pow_zero, mul_one, zero_mul, Nat.sub_zero, pow_one]
    exact mul_mem_mul (mem_span_singleton_self θ) (subset_span ⟨j, rfl⟩))
  choose a ha using hx
  let ε : τ ⊕ Unit × κ ≃ τ ⊕ κ := .sumCongr (.refl τ) (.uniqueProd κ Unit)
  have aux_sym_403 : AuxStruct153 (k := k) (Z t y fun _ : Unit => AlgHom.id Ω R) (D' ∘ ε) := by
    convert aux_lem_28687 f' ε using 1
    ext (i | i) <;> rfl
  refine ⟨Fin l ⊕ Fin M × Fin n, inferInstance, Sum.elim b fun p => a p.1 p.2, e, c + 1, θ, aux_sym_5355.pos, aux_sym_5355.ne,
    tb.trans (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩), fun f hf O aux_sym_8177 => ?_⟩
  obtain ⟨j, rfl⟩ := aux_sym_5355.mem hf
  rw [← ha]
  refine sum_mem (S := submoduleDef_60 D' e _ k aux_sym_8177.2) fun i _ => ?_
  have h := aux_lem_30460 ε (hc R _ P (fun _ => i) _ aux_sym_403 O aux_sym_8177)
  simp only [mul_one, add_zero, Finset.univ_unique, Finset.prod_singleton, AlgHom.id_apply] at h
  rw [Algebra.smul_def]
  refine h.smul ((mul_le_mul' ?_ (pow_le_pow_left' (aux_lem_31587 ?_) c)).trans_eq (pow_succ' _ _).symm)
  · exact aux_le_lem_7029 (algebraMap Ω R ∘ Sum.elim b fun p : Fin M × Fin n => a p.1 p.2) O (.inr (j, i))
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩

theorem aux_sym_7227 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_9394 : aux_sym_9017.cardDef_144) (rel : aux_sym_9017.auxDef_3761) (aux_sym_7269 : aux_sym_9017.auxDef_10264) (pow : aux_sym_9017.auxDef_12860) (aux_sym_4855 : aux_sym_9017.algHomComapDef_14)
    (model : aux_sym_9017.auxDef_11663) (init : aux_sym_9017.cardProdDef) (diag : aux_sym_9017.ringHomAlgHomComapDef_2) : aux_sym_9017.auxDef_1272 := by
  intro k _ _ wp Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D fg tb aux_sym_10732 aux_sym_3431 gt g₀
  obtain ⟨D₀, h_step_24963⟩ := aux_sym_53 aux_sym_7649 fg tb
  obtain ⟨D', f'⟩ := aux_sym_53 aux_sym_7649 (AuxNs15.trans fg aux_sym_10732.fg) (alg_hom_lem_93 tb aux_sym_10732.tb)
  obtain ⟨ι', _, b', e, c, θ, e0, t0, sub, hθ⟩ := aux_sym_62 model init h_step_24963 aux_sym_10732 aux_sym_3431 gt f'
  obtain ⟨M, G, aux_sym_4746, hG⟩ := aux_sym_7754 aux_sym_7649 aux_sym_1466 aux_sym_9242 aux_sym_9394 rel aux_sym_7269 pow aux_sym_4855 diag wp h_step_24963 aux_sym_10732 aux_sym_3431 gt g₀ f' b' (c + 1)
  refine (aux_sym_7269 k R f'.fg _ _ D' f' _ _).2 f'.tb.isAlgebraic_field (M + e) (Nat.add_pos_right _ e0) _ (mul_ne_zero aux_sym_4746 t0) fun O aux_sym_8177 => ?_
  obtain ⟨β, mem, -, eβ⟩ := aux_ne_zero_lem_662 (Sum.elim (algebraMap Ω R ∘ t) y) O
  refine aux_lem_24227 ?_ (aux_lt_lem_574 _ _) eβ.ge
  have h : ∀ a, O.valuation a ≤ ht (algebraMap Ω R ∘ b') O → ∀ f ∈ insert 1 (range y), aux_sym_6738 D' O (M + e) (G * θ * (a * f)) 1 := fun a p f q => by
    rw [show G * θ * (a * f) = a * (G * (θ * f)) by ring]
    refine ((hG O aux_sym_8177).mul (hθ f q O aux_sym_8177)).smul ((mul_le_mul' p le_rfl).trans_eq ?_)
    rw [mul_left_comm, ← pow_succ', inv_mul_cancel₀ (pow_pos (aux_lt_lem_574 _ _) _).ne']
  have o := (map_one O.valuation).trans_le (aux_le_lem_338 (algebraMap Ω R ∘ b') O)
  rcases mem with rfl | ⟨i | i, rfl⟩
  · simpa only [mul_one] using h 1 o 1 (.inl rfl)
  · obtain ⟨j, hj⟩ := sub ⟨i, rfl⟩
    simpa only [mul_one, Function.comp, hj, Sum.elim_inl] using h _ (aux_le_lem_7029 _ O j) 1 (.inl rfl)
  · simpa only [one_mul, Sum.elim_inr] using h 1 o _ (.inr ⟨i, rfl⟩)
end aux_sym_9017.AuxNs4367
