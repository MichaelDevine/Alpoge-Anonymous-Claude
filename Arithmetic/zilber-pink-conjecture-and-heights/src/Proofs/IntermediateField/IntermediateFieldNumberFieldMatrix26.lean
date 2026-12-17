import Proofs.Matrix.MatrixSubmoduleRingHom8
import Proofs.NumberField.NumberFieldMvpolyMatrix118
import Proofs.Galois.GaloisNumberFieldMatrix2

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs236
open Matrix Module aux_sym_6671 aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_8668 aux_sym_10314 auxDef_6)

def complexDef_428 : Prop := ∀ ζ : ℂ, IsAlgebraic ℚ ζ → ∃ N : ℕ, 0 < N ∧ ∀ O σ, AuxNs3849 O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ

section
variable {k : AuxStruct297} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ}
theorem aux_lem_11278 (h : aux_sym_7418 k P s) (a : ∀ O, Q O → P O) (e : s ≤ s') : aux_sym_7418 k Q s' := fun S hS =>
  (h S fun v aux_sym_6589 => (hS v aux_sym_6589).imp fun O c => ⟨a O c.1, c.2⟩).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))
theorem aux_lem_12440 (wt : aux_sym_10314) (h : aux_sym_7418 k P s) (h' : aux_sym_7418 k P' s') (a : ∀ O, Q O → P O ∨ P' O) : aux_sym_7418 k Q (s + s') := by
  have := (wt k).1 Bool Finset.univ (fun i => cond i P P') (fun i => cond i s s') Q (by rintro (_ | _) -; exacts [h', h])
    fun O _ c => (a O c).elim (fun c => ⟨true, Finset.mem_univ _, c⟩) fun c => ⟨false, Finset.mem_univ _, c⟩
  simpa using this
theorem aux_le_lem_6111 {k' : AuxStruct297} (h : k' ≤ k) : ∃ _ : NumberField k', finrank ℚ k' ≤ finrank ℚ k :=
  have i := IntermediateField.inclusion_injective h
  have := FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap i
  ⟨NumberField.of_module_finite ℚ _, LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion h).toLinearMap) i⟩
theorem aux_le_lem_3006 : 0 ≤ finrankLogDef_3 k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
theorem aux_sym_9449 {κ : Type} [Fintype κ] (ξ : κ → k) : 0 ≤ ht ξ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
end

theorem aux_sym_373 {r c c' W q A A' B L H d n t : ℝ} (aux_sym_6612 : 0 ≤ r) (c0 : 0 ≤ c) (h_step_5013 : 0 ≤ c') (aux_sym_1323 : 1 ≤ q) (A1 : 1 ≤ A) (aux_sym_9577 : 0 ≤ B)
    (h_step_43083 : 0 ≤ L) (t0 : 0 ≤ t) (d1 : 1 ≤ d) (n0 : 0 ≤ n) (w : 2 * r * c + 2 + c' + n ≤ W) (hA : W * q ^ 3 * A ≤ A')
    (ht : t = r * H / A' + B) (h : H ≤ c * (L + (c' + 1) * (d * q) ^ 2 + q * t)) :
    q ^ 3 * t + n ≤ L / A + W * q ^ 3 * (d ^ 2 + B) := by
  have rc : 0 ≤ r * c := mul_nonneg aux_sym_6612 c0
  have aux_sym_1492 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ aux_sym_1323 (by omega)
  have aux_sym_4257 : q ≤ q ^ 3 := le_self_pow₀ aux_sym_1323 (by omega)
  have d2 : 1 ≤ d ^ 2 := one_le_pow₀ d1
  have aux_sym_3147 : q ^ 3 ≤ q ^ 3 * A := le_mul_of_one_le_right (by positivity) A1
  have a0 : 0 < A' := lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)) hA
  obtain ⟨e, he⟩ : ∃ e, e = r * c / A' := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ div_nonneg rc a0.le
  have e1 : 2 * e * (q ^ 3 * A) ≤ 1 := by
    rw [he, show 2 * (r * c / A') * (q ^ 3 * A) = 2 * r * c * (q ^ 3 * A) / A' by ring, div_le_one a0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((mul_assoc W _ _).ge.trans hA)
  obtain ⟨F, hF⟩ : ∃ F, F = (c' + 1) * (d * q) ^ 2 := ⟨_, rfl⟩
  have aux_sym_849 : 0 ≤ F := by rw [hF]; positivity
  have aux_sym_5369 : F ≤ (c' + 1) * (q ^ 3 * d ^ 2) := by
    rw [hF, mul_pow, mul_comm (d ^ 2)]; gcongr
  rw [← hF] at h
  have h1 : t ≤ e * (L + F + q * t) + B := by
    refine ht.trans_le (add_le_add ?_ le_rfl)
    rw [he, div_mul_eq_mul_div, mul_assoc]; gcongr
  have e2 : 2 * e * q ≤ 1 := (mul_le_mul_of_nonneg_left (aux_sym_4257.trans aux_sym_3147) (by positivity)).trans e1
  have aux_sym_7858 : 2 * e * q ^ 3 ≤ 1 := (mul_le_mul_of_nonneg_left aux_sym_3147 (by positivity)).trans e1
  have h2 : t ≤ 2 * e * (L + F) + 2 * B := by nlinarith [mul_le_mul_of_nonneg_right e2 t0]
  have h3 : 2 * e * q ^ 3 * L ≤ L / A := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_right e1 h_step_43083]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q ^ 3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right aux_sym_7858 aux_sym_849
  have g : 1 ≤ q ^ 3 * d ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) d2
  have aux_sym_10106 := mul_le_mul_of_nonneg_right (show c' + 1 + n ≤ W by linarith) (show 0 ≤ q ^ 3 * d ^ 2 by positivity)
  have h7 := mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith) (show 0 ≤ q ^ 3 * B by positivity)
  nlinarith [mul_le_mul_of_nonneg_left g n0]

theorem aux_decl_348 (wt : aux_sym_10314) (h0 : auxDef_6) (f1 : aux_sym_2859.aux_sym_5369) (un : complexDef_428) (aux_sym_4629 : finrankDef_51) (m0 : aux_sym_67) (hK : K) (aux_sym_5630 : auxDef_10222) (aux_sym_9439 : intermediateFieldNumberFieldFinrankDef_61) {S : aux_sym_10109}
    (sz : numberFieldFinrankDef_115 S) (D : AuxStruct54) : ∃ W : ℕ, ∀ y y' x (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k] b (Q : Finset (aux_sym_3583 D.n ℝ))
      (A A' B q : ℝ), (S.C D).AuxStruct101 k₀ y → k₀ ≤ k → (S.C D).AuxStruct101 k y' → D.AuxNs458 b x → y ∈ D.aux_sym_179 b x →
      (∀ σ u, (S.C D).AuxNs1714 σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).AuxNs1714 σ x x' v) →
      (∀ x' (k : AuxStruct297) [NumberField k] ξ, complexDef_542 (S.C D) x k ξ → (S.C D).AuxStruct101 k x' → aux_sym_7418 k (fun O => H.aux_sym_9380 (S.C D) x O ∨
        (complexDef_221 (aux_sym_638 ((S.C D).θ 3 x)) (aux_sym_638 ((S.C D).θ 3 x')) O ∧ x' ∉ aux_sym_1032 (D.aux_sym_5807 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 b x) ∨
        aux_sym_7418 k (complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y'))) (finrankLogDef_3 k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  obtain ⟨c₂, sz⟩ := sz D
  obtain ⟨c₃, aux_sym_9439⟩ := aux_sym_9439
  have aux_sym_4428 := @aux_decl_445 D
  set C := S.C D with hC
  obtain ⟨AuxStruct50, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨N, aux_sym_3759, un⟩ := un _ hζ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have aux_sym_6612 : 0 ≤ r := by rw [hr]; positivity
  refine ⟨⌈2 * r * |c₂| + 2 + |c₃| + Real.log N⌉₊, fun y y' x k₀ k _ _ b Q A A' B q i₀ aux_sym_2730 i' aux_sym_4382 hy hQ aux_sym_6549 A1 aux_sym_2105 aux_sym_9577 hq hA => ?_⟩
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := aux_sym_4382.1.1
  let ρ := fun z => aux_sym_638 (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := aux_sym_6215 m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, aux_eq_lem_1983 h m'⟩
  have aux_sym_4746 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have aux_sym_10825 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((aux_sym_4746 σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ aux_sym_10825
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, aux_sym_5884⟩ := aux_le_lem_6111 (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : AuxStruct297) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.AuxStruct101 E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg aux_sym_6612 (aux_sym_9449 _)) aux_sym_2105) aux_sym_9577
  have R : ∀ (E : AuxStruct297) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      aux_sym_7418 E (fun O => H.aux_sym_9380 C x O ∨ complexDef_221 (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine aux_lem_11278 (aux_sym_6549 z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((aux_iff_lem_145 hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (AuxStruct50.model.ne x hx) fun _ => rfl).2.trans ?_) aux_sym_2105) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (AuxStruct50.model.ne x hx) fun _ => rfl).1 aux_sym_6612
  have aux_sym_8218 : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast aux_sym_5884.trans d₁) (mul_le_mul (Nat.cast_le.2 (aux_le_lem_6111 aux_sym_2730).2) ((le_add_of_nonneg_right zero_le_one).trans aux_sym_8218)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := aux_sym_9439 k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ aux_sym_8668 k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ aux_sym_10825 σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := aux_sym_4746 σ a
    rw [← e] at h ne ⊢
    exact aux_lem_11278 (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (aux_lem_11278 (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have aux_sym_7858 : ht ξ ≤ |c₂| * (finrankLogDef_3 k₀ + (|c₃| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg aux_le_lem_3006 t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self c₃) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ aux_sym_8668 k₀ (ρ x) \ {ρ x}))) le_rfl).trans aux_sym_8218) t0
    linarith
  let aux_sym_4990 : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, aux_sym_10075, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, aux_sym_4990 σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, aux_sym_4990 σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨aux_sym_7014, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (aux_sym_7014.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have aux_sym_755 := (wt k).1 _ (T.filter fun η => ∃ σ, aux_sym_4990 σ ∧ η = fun i => σ (ρ x i)) (fun η => complexDef_221 (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, AuxNs3849 O σ ∧ aux_sym_4990 σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := aux_eq_lem_1983 s.1 m
      obtain ⟨E, _, l, aux_sym_6275, aux_sym_6829⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨aux_sym_10825 τ fun a ha => h a (aux_sym_2730 ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (aux_sym_6275.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le aux_sym_10075)))))) (aux_lem_11278 (R E (aux_sym_2730.trans l)
          (fun i => aux_sym_6829 (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => aux_sym_6829 (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := aux_sym_6215 m0 s.1 hx hx (o.symm.trans e)
      exact aux_sym_4428 aux_sym_4629 m0 hK aux_sym_5630 aux_sym_4382 hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine aux_lem_11278 (aux_lem_12440 wt aux_sym_755 ((wt k).2.1 N aux_sym_3759) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (aux_sym_373 aux_sym_6612 (abs_nonneg _) (abs_nonneg _) (by linarith) A1 aux_sym_9577 aux_le_lem_3006 t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) (Nat.le_ceil _) hA ht' aux_sym_7858))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans aux_sym_10075)).trans_eq (by ring)
end AuxNs1671.AuxNs236
