import Proofs.Derivation.DerivationMvpolyPoly70

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.C.AuxNs5435
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P aux_sym_4729.K aux_sym_4729.AuxNs924
open aux_sym_4702 (aux_sym_6157 aux_sym_4014)
open M (aux_sym_6799 aux_sym_67 complexDef_498)
variable {F : ℕ → ℕ} {T : aux_sym_6157} {ξ x : T.X}
theorem aux_lem_9595 {f c c'} (v : Val ⊥ ξ f c') {g h : T.R} (e : T.φ f * T.ι g = T.ι h) (n : T.ev x g ≠ 0) (k : c * T.ev x g = T.ev x h) :
    Val ⊥ x f c := by
  obtain ⟨j, A, -, B, -, a, b, aux_sym_9577, e1, -⟩ := v
  have fx : ∀ f, f ∈ T.aux_sym_35 ⊥ := fun f γ q => by rw [Subgroup.mem_bot.1 q, map_one]; rfl
  have e2 : ∀ d, T.φ f * T.ι ((T.aux_sym_9676 g).coeff d) = T.ι ((T.aux_sym_9676 h).coeff d) := fun d => by
    have := congrArg (fun r => T.ι ((T.aux_sym_9676 r).coeff (d + j))) (show g * A = h * B from aux_injective_lem_259 (by rw [map_mul, map_mul, ← e, ← e1]; ring))
    simp only [map_mul, aux_sym_6157.aux_eq_lem_15515 a, aux_sym_6157.aux_eq_lem_15515 b, Polynomial.coeff_mul_monomial, ← e1] at this
    exact mul_right_cancel₀ ((map_ne_zero_iff _ aux_injective_lem_259).2 fun z => aux_sym_9577 (by rw [z, map_zero])) (Eq.trans (by ring) this)
  obtain ⟨d, -, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((Polynomial.eval₂_eq_sum_range _ _).symm.trans
    ((aux_sym_6157.ring_hom_complex_eq_lem_5 g x 1).trans (by rw [one_smul]))).trans_ne n)
  refine ⟨d, _, fx _, _, fx _, aux_sym_6157.coeff_lem_24 h d, aux_sym_6157.coeff_lem_24 g d, left_ne_zero_of_mul q, e2 d, mul_right_cancel₀ n ?_⟩
  rw [mul_right_comm, k, ← map_mul, ← map_mul]
  exact congrArg _ (aux_injective_lem_259 (by rw [map_mul, map_mul, ← e, ← e2]; ring))
variable (g : AuxStruct114 F) (r1 : complexDef_498 F)
include g r1

theorem aux_sym_5239 (va : auxDef_663) (aux_sym_8177 : M.auxDef_13631 F) : auxDef_2796 (aux_sym_8270 F) := by
  intro T m R m0 ξ ε gp n a i f aux_sym_5436 h
  obtain rfl := a.hn
  obtain ⟨e, he, hε⟩ := ring_hom_complex_eq_lem_9 gp
  have : aux_sym_2733 (aux_sym_6872 g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : aux_sym_2733 (aux_sym_6872 g m0.1) T.k 0 := ⟨m0.2.2.2.2.1⟩
  have t : ∀ b, aux_sym_9152 ℂ ((aux_sym_6872 g m0.1).aux_sym_326 10) (aux_sym_6799 m ξ) (e (T.φ (a.t b))) := fun b => by
    rw [(a.ht b).1, map_div₀, he, he]; exact complex_lem_154 (s := aux_sym_6872 g m0.1) r1 (complex_lem_383 _) (complex_lem_383 _)
  have v0 : T.aux_sym_10069 a.t ≠ 0 := right_ne_zero_of_mul ((m.jac a.I a.t fun b => (a.ht b).1).symm.trans_ne
    ((map_ne_zero_iff _ aux_injective_lem_259).2 fun z => aux_sym_5436 (by rw [z, mul_zero, map_zero])))
  have v1 : T.aux_sym_10069 (Function.update a.t i f) = T.aux_sym_10069 a.t * T.φ (a.d i f) ^ T.k := by
    have : (of fun p b => T.d p (Function.update a.t i f b)) = (of fun p b => T.d p (a.t b)) * updateCol 1 i fun j => a.d j f :=
      Matrix.ext fun p b => ((((va T).2.2 m _).2 a).1 _ _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans (by
        rw [Function.update_apply]; split_ifs; exacts [rfl, (a.ht b).2 j]) updateCol_apply.symm))
    simp only [aux_sym_6157.aux_sym_10069, this, det_mul, ← cramer_apply, cramer_one, Module.End.one_apply, mul_pow, map_mul, map_pow, mul_assoc]
  have := aux_sym_8177 T m _ (aux_lem_8788 m0 ((aux_sym_6872 g m0.1).up (i := 0) (j := 10))) ξ e a.t (Function.update a.t i f) gp.1 he (complex_lem_97 fun b => complex_lem_215 (t b) (by
    rw [Function.update_apply]; split_ifs; exacts [hε f ▸ complex_lem_202 h ((aux_sym_6872 g m0.1).up (i := 0)), t b]))
  rw [v1, mul_div_cancel_left₀ _ v0, map_pow, hε] at this
  exact complex_lem_202 (complex_lem_390 (s := aux_sym_6872 g m0.1) (k := 11) r1 T.kpos (complex_lem_202 this ((aux_sym_6872 g m0.1).aux_decl_289 10).ge)) ((aux_sym_6872 g m0.1).up (j := 99))

theorem aux_lem_14229 (en : M.complexDef_352 F) (aux_sym_4045 : M.auxDef_6583 F) : complexCardDef_7 (aux_sym_8270 F) := by
  intro T m R m0 ξ ε gp ι _ f c h
  classical
  obtain ⟨e, he, hε⟩ := ring_hom_complex_eq_lem_9 gp
  replace h : ∀ i, aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (ε (f i)) := fun i _ => h (i, ())
  choose P p1 p2 u aux_sym_838 using fun i => lead (m := m) he (ω := T.φ (f i)) (hε (f i) ▸ h i)
  have : aux_sym_2733 (aux_sym_6872 g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : aux_sym_2733 (aux_sym_6872 g m0.1) (Fintype.card ι) 0 := ⟨c⟩
  have e1 : ∀ i, ε (f i) * T.ev ξ (aeval m.z (P i)) = T.ev ξ (u i) := fun i => by rw [← hε, ← he, ← he, ← map_mul, aux_sym_838]
  have t : ∀ i, aux_sym_9152 ℂ ((aux_sym_6872 g m0.1).aux_sym_326 9) (aux_sym_6799 m ξ) (T.ev ξ (aeval m.z (P i))) := fun i => complex_lem_202 (aux_lem_21178 m0.1 m0.2.1
    (P := map (algebraMap aux_sym_4014 ℂ) (P i)) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p1 i).1, fun α => by
      rw [coeff_map]; exact K.P.aux_sym_2284 _ ((p1 i).2 α)⟩ (mvpoly_lem_295 (aux_lem_17504 (Int.ofNat_le.2 (K.P.aux_sym_105 m0.1 (k := 1))) (K.P.aux_sym_105 m0.1))) (by simp)
        (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)) (aux_sym_4136 g (n := 9) (by omega) R)
  have G := aux_sym_4045 T m _ (aux_lem_8788 m0 ((aux_sym_6872 g m0.1).up (i := 0) (j := 11))) (ι ⊕ ι) (Sum.elim (fun i => aeval m.z (P i)) u) (aux_sym_5 _ _ _) fun i =>
    aux_sym_7434 ((en T m _ (aux_lem_8788 m0 ((aux_sym_6872 g m0.1).up (i := 0) (j := 10))) _).1 ξ gp.1 (by
      cases i with
      | inl i => exact complex_lem_202 (t i) (aux_sym_6872 g m0.1).up
      | inr i => rw [Sum.elim_inr, ← e1]; exact aux_lem_16807 (s := aux_sym_6872 g m0.1) r1 (complex_lem_202 (h i) ((aux_sym_6872 g m0.1).up (i := 0))) (t i))) ((aux_sym_6872 g m0.1).aux_decl_289 10).ge
  obtain ⟨S, G, hS⟩ : ∃ S : (m.κ → ℂ) × (ι ⊕ ι → ℂ) → Prop, aux_sym_7604 (F ((aux_sym_6872 g m0.1).aux_sym_326 11)) S ∧ ∀ w, S w ↔ ∃ x, (aux_sym_6799 m x, fun i =>
    T.ev x (Sum.elim (fun i => aeval m.z (P i)) u i)) = w := ⟨_, G, fun _ => Iff.rfl⟩
  refine ⟨fun v => ∃ w : (m.κ → ℂ) × (ι ⊕ ι → ℂ), S w ∧ ∀ i, w.2 (.inl i) ≠ 0 ∧ v i * w.2 (.inl i) = w.2 (.inr i), ?_,
    ⟨_, (hS _).2 ⟨ξ, rfl⟩, fun i => ⟨(map_ne_zero_iff _ gp.1).2 (p2 i), e1 i⟩⟩, fun v ⟨w, q, k⟩ => ?_⟩
  · have := AuxNs366.aux_lem_10622.aux_sym_6872 g m0.1
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g m0.1) (K.P.aux_lem_13039 G ((aux_sym_6872 g m0.1).aux_decl_289 11).ge)).comp
    exact aux_sym_10488 (aux_sym_6872 g m0.1) 99
  · obtain ⟨x, rfl⟩ := (hS _).1 q
    exact ⟨x, fun i => aux_lem_9595 (gp.2 _) (aux_sym_838 i) (k i).1 (k i).2⟩

theorem aux_sym_10288 (va : auxDef_663) (en : M.complexDef_352 F) (aux_sym_3555 : auxDef_2796 F) : complexDef_564 (aux_sym_8270 F) := by
  intro T m R m0 ξ ε gp D o K μ ψ n a a' c c' γ π aux_sym_3262 h hp aux_sym_7356 aux_sym_5436 _
  obtain ⟨e, he, hε⟩ := ring_hom_complex_eq_lem_9 gp
  obtain ⟨π₀, p, -⟩ := (va T).2.1 γ
  have aux_sym_9551 : ∀ f, ψ (π₀ f) = π (ψ f) := fun f => let ⟨_, q, k⟩ := aux_sym_3262.pull γ π₀ p; (k f).trans (eq_of_alg_hom_complex_lem q hp _)
  choose r hr using fun i => aux_surjective_lem_18 va p (a.t i)
  obtain ⟨s, sF, aux_sym_10836, a2, h_step_5113⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.aux_sym_326 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ s.aux_sym_326 99 = aux_sym_8270 F R :=
    ⟨aux_sym_6872 g m0.1, rfl, fun _ => (aux_sym_6872 g m0.1).up (i := 0), aux_sym_4136 g (n := 1) (by omega), rfl⟩
  subst sF
  have : aux_sym_2733 s (Fintype.card m.κ) 0 := ⟨m0.2.1.trans (aux_sym_10836 0)⟩
  have : aux_sym_2733 s n 0 := ⟨a.hn.trans_le (m0.2.2.2.1.trans (aux_sym_10836 0))⟩
  have aux_sym_5952 : ∀ b i, ψ (a.d i (π₀ (a'.t b))) = c.δ i ((pull c' (det_lem_41 γ) hp).t b) := fun b i => by rw [((h i).2.2 _).1, aux_sym_9551, (h b).2.1]; rfl
  have hY : ∀ i j, ψ (π₀ (a'.d j (r i))) = (pull c' (det_lem_41 γ) hp).δ j (c.t i) := fun i j => by
    rw [aux_sym_9551, ((h j).2.2 _).2, ← eq_of_derivation_complex_lem_20, ← aux_sym_9551, hr, (h i).1]; rfl
  have d : ∀ k i f, aux_sym_9152 ℂ (s.aux_sym_326 k) (aux_sym_6799 m ξ) (ε f) → aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) (aux_sym_6799 m ξ) (ε (a.d i f)) := fun k i f q =>
    s.aux_decl_289 k ▸ aux_sym_3555 T m _ (aux_lem_8788 m0 (aux_sym_10836 k)) ξ ε gp n a i f aux_sym_5436 q
  have aux_sym_8307 : ∀ b i, aux_sym_9152 ℂ (s.aux_sym_326 12) (aux_sym_6799 m ξ) (ε (a.d i (π₀ (a'.t b)))) := fun b i => d 11 i _ (by
    have z := fun j => complex_lem_202 (((en T m _ (aux_lem_8788 m0 (aux_sym_10836 9)) _).2 (aux_sym_7434 (aux_sym_7356 j) (aux_sym_10836 9))).1 ξ) (s.aux_decl_289 9).ge
    rw [← hε, p, (a'.ht b).1, map_div₀, aux_eq_lem_9955, aux_eq_lem_9955, map_div₀, he, he]
    exact complex_lem_154 r1 (z _) (z _))
  have aux_sym_4655 : ∀ i j, aux_sym_9152 ℂ (s.aux_sym_326 14) (aux_sym_6799 m ξ) (ε (π₀ (a'.d j (r i)))) := fun i j => aux_lem_7421 r1 a2 (J := of fun b i => ε (a.d i (π₀ (a'.t b))))
    (Y := of fun i j => ε (π₀ (a'.d j (r i)))) aux_sym_8307 (Matrix.ext fun b j => by
      have : ∑ i, a.d i (π₀ (a'.t b)) * π₀ (a'.d j (r i)) = if b = j then 1 else 0 := ψ.injective (by
        simp only [map_sum, map_mul, aux_sym_5952, hY, mul_comm (c.δ _ _), ← sum_eq_lem_272 c, aux_sym_7961.AuxNs165.dt, apply_ite ψ, map_one, map_zero, eq_comm])
      simpa only [map_sum, map_mul, apply_ite ε, map_one, map_zero, mul_apply, of_apply, one_apply] using congrArg ε this) i j
  have aux_sym_5923 : ∀ (a : AuxStruct245 m n) x, a.AuxStruct101 x → ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) ∧ ∀ f, ψ f ∈ μ.O (o.pr x) → ψ (a.d b f) ∈ μ.O (o.pr x) := fun a x q b =>
    let ⟨_, k, v⟩ := aux_sym_3262.co n a; ⟨(k b).1 ▸ ((v x q).2 b).1, fun f u => (k b).2 f ▸ ((v x q).2 b).2 _ u⟩
  have pm : ∀ x, a.AuxStruct101 x → ∀ f, ψ (π₀ f) ∈ μ.O (o.pr x) ↔ ψ f ∈ μ.O (o.pr (γ • x)) := fun x q f => by
    rw [aux_sym_9551, o.eqv]; exact ((hp _).2 _ ((aux_sym_3262.co n a).choose_spec.2 x q).1).1
  have h_step_25304 : ∀ x, a.AuxStruct101 x → a'.AuxStruct101 (γ • x) → ∀ i j, ψ (π₀ (a'.d j (r i))) ∈ μ.O (o.pr x) := fun x q q' i j =>
    (pm x q _).2 ((aux_sym_5923 a' _ q' j).2 _ ((pm x q _).1 ((hr i).symm ▸ (aux_sym_5923 a x q i).1)))
  choose κ aux_sym_5336 aux_sym_5555 using fun u : aux_sym_7815 n => aux_sym_4938 c _ ψ (a.d · ·) (fun i f => ((h i).2.2 f).1) (J := of _) (Y := of _) aux_sym_5952 hY
    (fun k f => aux_sym_9152 ℂ (s.aux_sym_326 (2 * k + 14)) (aux_sym_6799 m ξ) (ε f) ∧ ∀ x, a.AuxStruct101 x → a'.AuxStruct101 (γ • x) → ψ f ∈ μ.O (o.pr x))
    (fun k => by rw [map_zero, map_zero]; exact ⟨complex_lem_129 (aux_sym_4729.K.P.aux_sym_105 (s.aux_sym_8675 _)), fun _ _ _ => zero_mem _⟩)
    (fun b i => ⟨complex_lem_202 (aux_sym_8307 b i) s.up, fun x q q' => (aux_sym_5923 a x q i).2 _ ((pm x q _).2 (aux_sym_5923 a' _ q' b).1)⟩) (fun k f ⟨v, w⟩ => ⟨⟨complex_lem_202 v s.up, w⟩, fun j => by
      simp only [map_sum, map_mul]
      exact ⟨⟨complex_sum_lem_28 r1 (fun i => complex_lem_202 (aux_sym_4655 i j) s.up) fun i => d _ i f v, fun x q q' => sum_mem fun i _ => mul_mem (h_step_25304 x q q' i j)
        ((aux_sym_5923 a x q i).2 f (w x q q'))⟩, fun i => ⟨aux_lem_16807 r1 (complex_lem_202 (aux_sym_4655 i j) s.up) (complex_lem_202 v s.up), fun x q q' =>
          mul_mem (h_step_25304 x q q' i j) (w x q q')⟩⟩⟩) 3 u.1 u.2
  exact ⟨κ, complex_lem_97 fun u => complex_lem_97 fun v => complex_lem_202 (aux_sym_5336 u v).1 (s.up.trans_eq h_step_5113), fun x q q' u v => ⟨_, (aux_sym_3262.val x _ _).2 ⟨(aux_sym_5336 u v).2 x q q', rfl⟩⟩,
    fun u => (alg_hom_complex_eq_of_det_lem c' _ hp _ _).symm.trans (aux_sym_5555 u)⟩

end aux_sym_4729.C.AuxNs5435
