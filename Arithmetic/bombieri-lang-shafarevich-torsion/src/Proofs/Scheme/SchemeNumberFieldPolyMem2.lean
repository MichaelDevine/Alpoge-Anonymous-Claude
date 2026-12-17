import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.Complex.RingHomComplexExpExists
import Proofs.NumberField.NumberFieldPadicIdeal
import Proofs.Matrix.MatrixRingHomComplexEq7

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

namespace SchemeNumberFieldNs

open AlgebraicGeometry CategoryTheory

section
variable [Algebra aux_sym_4014 ℂ] {K L : aux_decl_563}

theorem aux_lem_10803 (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : AuxNs5938 σ L) : σ ∈ SchemeGaloisNs.aux_sym_34 ((algebraMap aux_sym_4014 ℂ) '' (K : Set aux_sym_4014)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨x, le hx⟩

theorem aux_lem_55 (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : AuxNs5938 σ L) : (σ : ℂ →+* ℂ).comp (aux_sym_363 K) = aux_sym_363 K :=
  RingHom.ext fun x => h ⟨x, le x.2⟩

theorem scheme_ring_hom_iff_lem {A : aux_sym_5167.aux_sym_6953.AuxNs6036 K} {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp (aux_sym_363 K) = aux_sym_363 K)
    {P P' : A.aux_decl_252 (aux_sym_363 K)} : auxDef_197 σ P P' ↔
      (Additive.toMul P').left = Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ (Additive.toMul P).left := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro e
    exact ⟨hσ, Over.OverMorphism.ext e.symm⟩

end

theorem aux_le_lem_9312 (K L : AuxStruct297) [NumberField K] [NumberField L] (D : ℕ) (S : Finset (AuxNs5604 K)) (le : K ≤ L)
    (hD : finrank ℚ L ≤ D) (h : ∀ w ∉ S, ¬ aux_sym_4569 w D.factorial → ∀ g, auxDef_11916 w g → ∀ z ∈ L, g.1 z = z) :
    Real.log |(discr L : ℝ)| ≤ D * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
      (D.factorial + AuxNs5712.auxDef_7910 D : ℕ)) := by
  have r := AuxNs5712.finrank_ideal_le_of_number_field_lem_3 K L D S le hD h
  set Y := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  have Y₀ : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _) (by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _)
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have F₀ : (0 : ℝ) ≤ ((D.factorial + AuxNs5712.auxDef_7910 D : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hL] at r
  calc _ ≤ (Y / finrank ℚ K + _) * finrank ℚ L := r
    _ ≤ (Y + _) * finrank ℚ L := by gcongr; exact div_le_self Y₀ hK
    _ ≤ (Y + _) * D := by gcongr
    _ = _ := mul_comm _ _

theorem aux_le_lem_85 (G D : ℕ) : Fintype.card (aux_sym_6119 (Fin G) 4) * auxDef_1742 G 4 ≤ auxDef_6927 G D := by
  simp only [auxDef_6927, aux_sym_6119, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h₁ : 4 ^ G * 4 ^ G ≤ G + auxDef_1742 G 4 + 16 ^ G + D := by
    rw [← mul_pow]
    norm_num
    omega
  have h₂ : auxDef_1742 G 4 ≤ G + auxDef_1742 G 4 + 16 ^ G + D :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  generalize G + auxDef_1742 G 4 + 16 ^ G + D = t at h₁ h₂ ⊢
  calc 4 ^ G * 4 ^ G * auxDef_1742 G 4 ≤ t * t := Nat.mul_le_mul h₁ h₂
    _ ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (2 * t + 14) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_34 (G M d : ℕ) (G₀ : G ≠ 0) (d₀ : d ≠ 0) : 2 * M ^ 4 ≤ d * auxDef_13393 G 1 M := by
  unfold auxDef_13393
  calc 2 * M ^ 4 = 2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1 := by ring
    _ ≤ (2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1) ^ (2 * G) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.self_le_factorial _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero d₀)

theorem bound {h_step_10505 C' D F₁ F₂ : ℕ} {s aux_sym_7216 aux_sym_5214 hgt ln : ℝ} (h_step_2367 : 1 ≤ h_step_10505) (s₀ : 0 ≤ s) (h_step_4967 : 0 ≤ aux_sym_7216) (h_step_25178 : 0 ≤ aux_sym_5214)
    (h_step_40507 : aux_sym_5214 ≤ D * (s + aux_sym_7216 + (F₁ + F₂ : ℕ))) (hh : hgt ≤ C' * (1 + aux_sym_5214)) (hn : ln ≤ h_step_10505 * (1 + hgt)) :
    max ln aux_sym_5214 ≤ (h_step_10505 * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) : ℕ) * (1 + s + aux_sym_7216) := by
  push_cast at h_step_40507 ⊢
  have h_step_37187 : (1 : ℝ) ≤ h_step_10505 := Nat.one_le_cast.2 h_step_2367
  have C₀ : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have D₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have F₀ : (0 : ℝ) ≤ F₁ + F₂ := by positivity
  set R := (1 + (D : ℝ) * (1 + F₁ + F₂)) * (1 + s + aux_sym_7216)
  have hQ : 1 + aux_sym_5214 ≤ R := by
    have : (D : ℝ) * (F₁ + F₂) * (s + aux_sym_7216) ≥ 0 := by positivity
    nlinarith
  have R₁ : 1 ≤ R := le_add_of_nonneg_right h_step_25178 |>.trans hQ
  have e : (h_step_10505 : ℝ) * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) * (1 + s + aux_sym_7216) = h_step_10505 * (C' + 1) * R := by ring
  rw [e]
  refine max_le ?_ ?_
  · calc ln ≤ h_step_10505 * (1 + hgt) := hn
      _ ≤ h_step_10505 * (1 + C' * (1 + aux_sym_5214)) := by gcongr
      _ ≤ h_step_10505 * ((C' + 1) * (1 + aux_sym_5214)) := by gcongr; nlinarith
      _ ≤ h_step_10505 * (C' + 1) * R := by rw [mul_assoc]; gcongr
  · calc aux_sym_5214 ≤ R := by linarith
      _ = 1 * 1 * R :=      by ring
      _ ≤ h_step_10505 * (C' + 1) * R := by gcongr; linarith

end SchemeNumberFieldNs

open AlgebraicGeometry CategoryTheory SchemeNumberFieldNs in
theorem aux_sym_811 : auxDef_8125 → AuxNs2482 → auxDef_13861 → finrankAlgHomDef_8 → AuxNs2997 → auxDef_3114 → auxDef_85 →
    AuxNs6245 → auxDef_10510 := by
  intro principal aux_sym_5385 aux_sym_1592 kernel inertia h_step_53100 denom aux_sym_7162 aux_sym_2087 M₀ C mono h_step_7816 theta K _ A S good
    h_step_29391
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (aux_sym_4014 →+* ℂ) := ⟨(IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom⟩
  let _ : Algebra aux_sym_4014 ℂ := e.toAlgebra
  let B : AuxNs4256 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨U, t, u, hu⟩ := of_ring_hom_complex_lem_76 B (e.comp (algebraMap K aux_sym_4014))
  obtain ⟨m, ⟨aux_sym_8464⟩⟩ := (aux_lem_15236.2 K B e).choose_spec 16 (by decide) dvd_rfl
  obtain ⟨k, ⟨Z⟩⟩ := aux_sym_4888 K B e m aux_sym_8464.aux_sym_10633 U t u hu
  obtain ⟨X, hX⟩ := aux_sym_4623 K B e m aux_sym_8464.aux_sym_10633 U t u hu k Z
  have inf := inertia K B e m aux_sym_8464.aux_sym_10633 U t u hu k Z X hX
  have aux_sym_4639 := aux_sym_1309 aux_sym_4753
  have sU := aux_sym_10546 aux_sym_4753
  have lift := (aux_sym_5679 aux_sym_4753 aux_sym_4639 sU) K B e m aux_sym_8464.aux_sym_10633 U t u hu k Z X hX
  set G := 8 * dim B with hG
  set M := auxDef_3105 M₀ G with hM
  obtain ⟨W, ψ, χ, i₀, hsum⟩ := principal _ _ _ X
  have sl := aux_sym_5385 _ _ _ X _ W ψ χ i₀ hsum
  have G₀ : G ≠ 0 := mul_ne_zero (by norm_num) h_step_29391
  have M₀' : M ≠ 0 := mul_ne_zero (h_step_7816 G) (by positivity)
  have aux_sym_2075 : 4 * (auxDef_1742 G 4).factorial ∣ M := dvd_mul_left _ _
  obtain ⟨L, _, z, hKL, aux_sym_8921, h_step_36422, hzi, h_step_43967⟩ := kernel K e G M W G₀ M₀' (dvd_mul_of_dvd_right (dvd_mul_right 4 _) _)
    (sl.1 e inf.1)
  obtain ⟨⟨f, hf⟩, h_step_32633⟩ := h_step_53100 G M L z hzi M₀' aux_sym_2075
  set D := finrank ℚ K * auxDef_13393 G 1 M with hD
  obtain ⟨n, n₀, hn, aux_sym_1264, u₀, l, Φ, heq⟩ := denom G M L z hzi M₀' aux_sym_2075 f D hf aux_sym_8921
  have hθ := theta G M M₀' (dvd_mul_right _ _) L z
  rw [h_step_36422] at hf h_step_32633 aux_sym_1264 heq
  have aux_sym_7472 : ∀ w ∉ S, ¬ aux_sym_4569 w D.factorial → ∀ g : AuxNs181 K, auxDef_11916 w g → ∀ x ∈ L, g.1 x = x := by
    intro w hw h_step_10580 g ⟨E, hE⟩ x hx
    obtain ⟨σ, hσ⟩ := aux_sym_2950.T.aux_lem_5192 e g.1
    have h_step_15318 : σ ∈ SchemeGaloisNs.aux_sym_34 (e '' (K : Set aux_sym_4014)) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hσ, g.2 y hy]
    have h_step_47346 : AuxNs6688 B w := fun g' ⟨E', h_step_42058⟩ j P hj hP => by
      let γ : aux_sym_4014 ≃ₐ[ℚ] aux_sym_4014 := AlgEquiv.ofRingEquiv (f := g'.1) fun q => by
        rw [eq_ratCast (algebraMap ℚ aux_sym_4014), map_ratCast]
      exact good w hw γ (fun y => g'.2 y y.2) ⟨E'.p, E'.prime, E'.e, E'.above, fun y hy => by
        have := h_step_42058 y hy
        rwa [pow_one] at this⟩ j P (by simpa [aux_sym_4569] using hj) hP
    have aux_sym_7538 := (sl.2 ⟨σ, h_step_15318⟩).2 E.p E.prime.1 (inf.2 w E g ⟨σ, h_step_15318⟩ h_step_47346 hE hσ)
    have aux_sym_2382 : D < E.p := by
      by_contra h
      exact h_step_10580 ((aux_iff_lem_249 E _).2 (Nat.dvd_factorial E.prime.1.pos (not_lt.1 h)))
    have hp : ¬ E.p ∣ 2 * M ^ 4 := fun h => by
      have := Nat.le_of_dvd (by positivity) h
      have := aux_le_lem_34 G M (finrank ℚ K) G₀ finrank_pos.ne'
      omega
    have mem := (h_step_43967 ⟨σ, h_step_15318⟩).2 fun y hy => aux_sym_7538 _ y hp hy
    apply e.injective
    rw [← hσ]
    exact mem _ ⟨x, hx, rfl⟩
  have surj : Function.Surjective Z.cover := by
    intro P
    obtain ⟨v, rfl⟩ := hu.surj P
    obtain ⟨R, hR⟩ := Z.aux_sym_5808.aux_lem_29120
    refine ⟨R.symm (Z.linear⁻¹ *ᵥ v), ?_⟩
    rw [Z.aux_sym_7629, ← hR, R.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ Z.det_ne_zero.isUnit, one_mulVec]
  choose x hx using surj
  have h_step_24484 : ∀ a, χ.real ((ψ i₀).real a) = a := by
    obtain ⟨d, d₁, hd⟩ := hsum.scalar
    intro a
    rw [hd, d₁, one_smul]
  have iff : ∀ σ (h : AuxNs5938 σ L) b b', W.auxDef_8468 ⟨σ, aux_lem_10803 hKL h⟩ b b' ↔ auxDef_8468 (matrixComplexDef_130 W.Ω) σ b b' :=
    fun σ h b b' => aux_sym_1592 G _ W ⟨σ, aux_lem_10803 hKL h⟩ b b' ((h_step_43967 ⟨σ, aux_lem_10803 hKL h⟩).1 (aux_lem_10803 le_rfl h))
  refine ⟨e.toAlgebra, L, ‹_›, V (Fin G), aux_sym_6119 (Fin G) 4, inferInstance, inferInstance, G, auxDef_1742 G 4, n,
    ⟨{ p := matrixComplexDef_130 W.Ω
       down := Z.cover.comp χ.real.toAddMonoidHom
       up := fun a => (ψ i₀).real (x a)
       f := f
       le := hKL
       ne := n₀
       aux_sym_6535 := fun b h => by
         obtain ⟨i, hi⟩ := (aux_sym_6098 _ _ _ W 4 (by norm_num) ⟨2, rfl⟩).2.1 b
         exact hi (congrFun h i)
       down_up := fun a => by
         change Z.cover (χ.real ((ψ i₀).real (x a))) = a
         rw [h_step_24484]
         exact hx a
       aux_sym_9975 := fun σ h b => (aux_sym_4639 _ _ _ W ⟨σ, aux_lem_10803 hKL h⟩ b).imp fun b' hb => (iff σ h b b').1 hb
       fld_2228 := fun σ h b b' c c' hb hc => (iff σ h _ _).1 (aux_sym_8330 aux_sym_4753 aux_sym_4639 sU _ _ _ W _ _ _ _ _
         ((iff σ h _ _).2 hb) ((iff σ h _ _).2 hc))
       fld_118 := fun σ h b b' hb => (scheme_ring_hom_iff_lem (aux_lem_55 hKL h)).2
         ((lift.2.2 ⟨σ, aux_lem_10803 hKL h⟩ _ _).1 ((sl.2 ⟨σ, aux_lem_10803 hKL h⟩).1 b b' ((iff σ h b b').2 hb)))
       fld_2371 := fun σ h a a' ha => (iff σ h _ _).1 (AuxNs4722.aux_lem_30613 (hsum.embedding i₀)
         ((lift.2.2 ⟨σ, aux_lem_10803 hKL h⟩ _ _).2 (by
           have h₁ := congrArg aux_sym_3628.aux_decl_92 (hx a)
           have h₂ := congrArg aux_sym_3628.aux_decl_92 (hx a')
           exact h₂.trans (((scheme_ring_hom_iff_lem (aux_lem_55 hKL h)).1 ha).trans (congrArg (_ ≫ ·) h₁.symm)))))
       aux_sym_9801 := aux_sym_1264
       dependent := h_step_32633
       equations := ⟨u₀, l, Φ, heq⟩
       aux_sym_7162 := by
         obtain ⟨b, hb₁, hb₂, h_step_49465⟩ := aux_sym_7162 K B e m aux_sym_8464.aux_sym_10633 U t u hu k Z X G W χ f hX
           (fun a => ⟨_, h_step_24484 a⟩) hf
         obtain ⟨χ', hχ'⟩ := (aux_sym_2087 K ℂ A (aux_sym_363 K)).2.2.1 (Z.cover (χ.real b)) h_step_49465
         exact ⟨b, χ', hb₁, hb₂, hχ'⟩ }⟩, ?_, ?_⟩
  · exact (aux_le_lem_85 G D).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have h_step_25178 : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _
    have hh : logHeight z.y ≤ C (G + M + D) * (1 + Real.log |(discr L : ℝ)|) :=
      hθ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (by omega))) (by linarith))
    exact bound (Nat.one_le_pow _ _ (by positivity)) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
      (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) h_step_25178 (aux_le_lem_9312 K L D S hKL aux_sym_8921 aux_sym_7472) hh hn

end AuxNs4304.AuxNs108
