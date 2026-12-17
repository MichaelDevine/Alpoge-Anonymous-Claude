import Proofs.Polynomial.PolyMatrixRingHomMem3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752 aux_sym_8729
open aux_sym_4702.aux_sym_6157 (aux_injective_lem_259 aux_eq_lem_11073 aux_eq_lem_9955)
theorem aux_decl_67 (a1 : AuxNs76) (aux_sym_1403 : auxDef_5913) (aux_sym_2804 : H.AuxNs6120) (aux_sym_5344 : aux_sym_67.auxDef_13838) : aux_sym_10 := fun D C T o m is => by
  classical
  obtain ⟨ζ, h_step_46274, aux_sym_1274⟩ := is.aux_sym_1274
  obtain ⟨ζ', h_step_4048, aux_sym_10648⟩ : ∃ ζ' : ℂ, IsAlgebraic ℚ ζ' ∧ ((∀ i, D.AuxStruct153 3 T.k fun y => C.θ 3 y i) → ∀ σ x x' x'' u u'' α β, σ ζ' = ζ' →
      D.AuxNs199 D α → D.AuxNs199 D β → C.AuxNs1714 σ x x' u → C.AuxNs1714 σ (aux_sym_79 α x) x'' u'' → aux_sym_5838 u u'' α β → ∀ i j,
        σ (C.θ 3 (aux_sym_79 α x) i / (D.aux_sym_9256 (aux_decl_38 α) x ^ T.k * C.θ 3 x j)) = C.θ 3 (aux_sym_79 β x') i / (D.aux_sym_9256 (aux_decl_38 β) x' ^ T.k * C.θ 3 x' j)) := by
    by_cases h : ∀ i, D.AuxStruct153 3 T.k fun y => C.θ 3 y i
    · exact (aux_sym_2804 D C T.k h).imp fun _ p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨0, isAlgebraic_zero, fun p => (h p).elim⟩
  refine ⟨.adjoin ℚ {ζ, ζ', C.ζ 3}, IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl | rfl)
    exacts [h_step_46274.isIntegral, h_step_4048.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral]), fun s K ε W ψ l H N aux_sym_4070 le => ?_⟩
  obtain ⟨-, den, pull, val, -, aux_sym_5190, reg, -⟩ := a1 D C s K T o m ε W ψ l H N aux_sym_4070
  have pl : ∀ {M γ}, γ ∈ D.aux_sym_5807 M → ∀ {y}, y ∈ D.X → ∀ a z, W.aux_sym_9184 y (W.π (aux_sym_3395 γ.1) a) z ↔ W.aux_sym_9184 (aux_sym_47 γ y) a z := fun g _ t a z =>
    aux_eq_lem_2869 _ _ ▸ pull 1 _ (aux_lem_11085 g) _ t a z
  refine ⟨fun σ y y' u fx m₀ => ?_, fun M l a h => ?_⟩
  swap
  · obtain ⟨A, hA⟩ := aux_lem_2095 aux_sym_4070 aux_sym_5344 l h
    refine ⟨insert ⟨ζ, mem_algebraicClosure_iff.2 h_step_46274⟩ (insert ⟨C.ζ M, mem_algebraicClosure_iff.2 (C.base M l.1 l.2).2⟩ A), fun σ f => ?_⟩
    have aux_sym_619 : σ (C.ζ M) = C.ζ M := f _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨y', u, m₀, c⟩ := (C.ex M σ l.1 l.2 aux_sym_619).1 _ (mem_connectedComponentIn D.mem)
    obtain ⟨Φ, aux_sym_10448, -, mv⟩ := aux_sym_1274 σ _ _ u (f _ (Finset.mem_insert_self _ _)) m₀ (C.wf _ _ _ _ m₀).2.2.1
    obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) aux_sym_10448.2.1
    have := aux_sym_4629 aux_sym_4070 m₀ aux_sym_10448.2.1 mv hΨ l h
    rw [hA (fun c p => f c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p))) aux_sym_619 m₀ c aux_sym_10448.2.1 mv hΨ] at this
    exact ⟨⟨_, _, _, m₀, c⟩, fun x x' v z mk c' => this x x' v z mk (aux_lem_30736 c' (aux_lem_4726 c))⟩
  have aux_sym_403 : ∀ c ∈ ({ζ, ζ', C.ζ 3} : Set ℂ), σ c = c := fun c p => fx c (le (IntermediateField.subset_adjoin _ _ p))
  obtain ⟨Φ, aux_sym_10448, aux_sym_8275, mv⟩ := aux_sym_1274 σ _ _ u (aux_sym_403 _ (.inl rfl)) m₀ (C.wf _ _ _ _ m₀).2.2.1
  obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) aux_sym_10448.2.1
  have aux_sym_539 : ∀ {M a}, AuxNs1460 M → a ∈ W.AuxNs34 M → W.aux_sym_8668 σ M (u M) a (Ψ a) := aux_sym_4629 aux_sym_4070 m₀ aux_sym_10448.2.1 mv hΨ
  have aux_sym_7754 : ∀ (a b : W.F) (S : Finset W.F) (L : ℕ), 0 < L → (∀ x x' v, (∀ c ∈ S, ∃ z, W.aux_sym_9184 x c z) → C.AuxNs1714 σ x x' v →
      aux_sym_2711 L (v L) (u L) → ∃ z, W.aux_sym_9184 x' (Ψ a) z ∧ W.aux_sym_9184 x' b z) → Ψ a = b := fun a b S L p h => by
    obtain ⟨M, l, q⟩ := aux_sym_5190 (a - Ψ.symm b)
    obtain ⟨x, t, e⟩ := den (insert (a - Ψ.symm b) S)
    obtain ⟨z, e1, e2⟩ := e _ (Finset.mem_insert_self _ _)
    have p' := mul_pos p l.1
    obtain ⟨x', v, mk, c⟩ := aux_exists_lem_121 m₀ p' (l.2.mul_left L) t
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := h x x' v (fun c p => (e c (Finset.mem_insert_of_mem p)).imp fun _ p => p.1) mk
      (aux_decl_44 mk m₀ p' (dvd_mul_right _ _) c)
    have := aux_sym_539 l q x x' v z mk (aux_decl_44 mk m₀ p' (dvd_mul_left _ _) c) e1
    rw [map_sub, Ψ.apply_symm_apply] at this
    rw [sub_eq_zero.1 (e2 ((map_eq_zero σ).1 ((aux_eq_lem_9127 this (aux_lem_20678 aux_sym_3055 aux_sym_2416)).trans (sub_self w)))), Ψ.apply_symm_apply]
  have aux_sym_10622 : ∀ l, T.φ (ψ (W.ζ 1 l)) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := aux_sym_4070.aux_sym_10622 1 l
    rw [map_one, inv_one, map_one] at this
    exact eq_div_of_mul_eq ((map_ne_zero_iff _ aux_injective_lem_259).2 T.aux_sym_5277.1) this
  refine ⟨Ψ, fun c c' e => ψ.injective (T.φ.injective ?_), fun i l => ψ.injective (T.φ.injective ?_), fun M l a =>
    ⟨⟨fun h => aux_iff_lem_75.2 fun γ g => ?_, fun h => aux_iff_lem_75.2 fun γ g => (aux_sym_7754 a _ {a} M l.1 fun x x' v e mk c => ?_).symm⟩, aux_sym_539 l⟩,
    fun d α β x₁ x₁' u₁ h h' m₁ l₁ i l => ?_⟩
  · rw [hΨ, aux_sym_4070.cs, aux_sym_4070.cs, aux_eq_lem_9955]
    exact congrArg _ (aux_eq_lem_11073 fun x => (aux_sym_10448.1 c x).trans (e.symm.trans (AlgHom.commutes (T.ev x) c').symm))
  · rw [hΨ, aux_sym_1752.f, map_div₀, map_div₀, aux_sym_10622, aux_sym_10622, div_div_div_cancel_right₀ ((map_ne_zero_iff _ aux_injective_lem_259).2 T.aux_sym_5277.1), map_div₀, aux_eq_lem_9955, aux_eq_lem_9955, aux_sym_8275, aux_sym_8275]
  · obtain ⟨M₁, l₁, q⟩ := aux_sym_5190 a
    obtain ⟨x, t, e⟩ := den {a, W.π (aux_sym_3395 γ.1) a, W.π (aux_sym_3395 γ.1) a - a}
    obtain ⟨z₁, e1, -⟩ := e a (by simp)
    obtain ⟨z₂, e2, -⟩ := e (W.π (aux_sym_3395 γ.1) a) (by simp)
    obtain ⟨z, aux_sym_7858, aux_sym_755⟩ := e (W.π (aux_sym_3395 γ.1) a - a) (by simp)
    have p := mul_pos l.1 l₁.1
    obtain ⟨x', v, mk, c⟩ := aux_exists_lem_121 m₀ p (l.2.mul_right M₁) t
    obtain ⟨x'', v', mk', c'⟩ := aux_exists_lem_121 m₀ p (l.2.mul_right M₁) (aux_sym_9938 g t)
    obtain ⟨δ, d3, rfl, h_step_24808⟩ := aux_lt_lem_509 mk (aux_lem_27808 mk' (aux_sym_10111 l.2 g) t)
    have aux_sym_1133 : δ ∈ D.aux_sym_5807 M := aux_iff_lem_611.2 ⟨(aux_iff_lem_611.1 d3).1, aux_lem_1067.2 (eq_of_zmod_lem_216 mk l.1 (by
      rw [← map_mul, ← aux_lem_1067.1 (h_step_24808 M l.1), map_mul, aux_lem_1067.1 (aux_iff_lem_611.1 g).2, map_one, mul_one, one_mul,
        aux_lem_1067.1 (aux_decl_44 mk' mk p (dvd_mul_right _ _) (aux_lem_30736 c' (aux_lem_4726 c)))]))⟩
    have k := (pl aux_sym_1133 (C.wf _ _ _ _ mk).2.1 _ _).2 (aux_sym_539 l₁ q _ _ v' z₂ mk' (aux_decl_44 mk' m₀ p (dvd_mul_left _ _) c') ((pl g t _ _).1 e2))
    rw [aux_iff_lem_75.1 h δ aux_sym_1133] at k
    exact sub_eq_zero.1 (aux_sym_755 ((aux_eq_lem_9127 aux_sym_7858 (aux_lem_20678 e2 e1)).trans (sub_eq_zero.2 (σ.injective
      (aux_eq_lem_9127 k (aux_sym_539 l₁ q _ _ v z₁ mk (aux_decl_44 mk m₀ p (dvd_mul_left _ _) c) e1))))))
  · obtain ⟨z, e⟩ := e a (Finset.mem_singleton_self a)
    exact ⟨σ z, aux_sym_539 l h _ _ v z mk c e, (pl g (C.wf _ _ _ _ mk).2.1 _ _).2 (aux_sym_539 l h _ _ _ z (aux_lem_331 mk (aux_sym_10111 l.2 g))
      (one_mul (u M) ▸ aux_lem_7282 (aux_iff_lem_611.1 g).2 c) e)⟩
  · obtain z0 | z0 := eq_or_ne (W.ζ 1 i) 0
    · rw [z0, div_zero, div_zero, map_zero]
    obtain ⟨M, aux_sym_2908, q⟩ := aux_sym_5190 (W.ζ α l / W.ζ 1 i)
    have p := mul_pos three_pos (pow_pos h.1 2)
    refine aux_sym_7754 _ _ (Finset.univ.image (W.f i)) (M * (3 * d ^ 2)) (mul_pos aux_sym_2908.1 p) fun x x' v e mk c => ?_
    obtain ⟨t, t', aux_sym_10146, -⟩ := C.wf _ _ _ _ mk
    have aux_sym_517 : C.θ 3 x i ≠ 0 := fun z => by
      obtain ⟨I, n, -⟩ := m.aux_sym_8220 (o.sec x)
      obtain ⟨a, ha⟩ := aux_sym_4070.is.2.1.2
      rw [map_mul, ha x t] at n
      have n' := right_ne_zero_of_mul (left_ne_zero_of_mul n)
      obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := (((val 1 1 aux_lem_5485 _ i).2 x t).2 n').2
      obtain ⟨w, -, aux_sym_3055, -⟩ := e (W.f i (ε (I 0))) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have := map_mul (W.ev x) ⟨_, aux_sym_3055⟩ ⟨_, aux_sym_8407⟩
      rw [aux_sym_6691, z, zero_div, mul_zero, show (⟨_, aux_sym_3055⟩ * ⟨_, aux_sym_8407⟩ : W.L x) = 1 from Subtype.ext (show W.f _ _ * W.f _ _ = 1 by
        rw [aux_sym_1752.f, aux_sym_1752.f, div_mul_div_cancel₀ z0, div_self ((reg x t _).1 n').1]), map_one] at this
      exact one_ne_zero this
    obtain ⟨-, -, ρ, aux_sym_9724, hρ⟩ := (C.ex 3 σ three_pos dvd_rfl (aux_sym_403 _ (.inr (.inr rfl)))).2 _ _ _ mk aux_sym_10146
    have h_step_28617 : C.θ 3 x' i ≠ 0 := by
      rw [hρ]
      exact mul_ne_zero aux_sym_9724 ((map_ne_zero σ).2 aux_sym_517)
    obtain ⟨A, a⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
    obtain ⟨B, b⟩ := (aux_iff_lem_2089.1 h').2.2.2.2.1
    obtain ⟨w, aux_sym_4542, lw, -⟩ := (aux_sym_1403 D C σ d α x x' v h mk).2.2 β A B (u₁ (3 * d ^ 2)) 3 h' a b ⟨three_pos, dvd_rfl⟩
      (aux_lem_30736 (aux_lem_4726 (aux_lem_22748 m₁ p (dvd_mul_right _ _))) (C.wf _ _ _ _ m₁).2.2.1) (aux_lem_1067.2 (by
        rw [map_mul, map_mul, aux_eq_lem_9811 m₀ m₁ l₁ a b _ p, aux_lem_1067.1 (aux_decl_44 mk m₀ (mul_pos aux_sym_2908.1 p) (dvd_mul_left _ _) c)]))
    refine ⟨_, aux_sym_539 aux_sym_2908 q _ _ v _ mk (aux_decl_44 mk m₀ (mul_pos aux_sym_2908.1 p) (dvd_mul_right _ _) c) (((val d α h i l).2 x t).2 aux_sym_517).1, ?_⟩
    rw [aux_sym_4070.is.2.2, aux_sym_10648 (fun i => mul_one T.k ▸ (aux_sym_4070.is.2.1.1.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X _ _, fun _ _ =>
      (MvPolynomial.eval_X _).symm⟩) σ x x' _ v w α β (aux_sym_403 _ (.inr (.inl rfl))) (aux_sym_369 h) (aux_sym_369 h') mk aux_sym_4542 lw, ← aux_sym_4070.is.2.2]
    exact (((val d β h' i l).2 x' t').2 h_step_28617).1
end aux_sym_6671.aux_sym_2206
