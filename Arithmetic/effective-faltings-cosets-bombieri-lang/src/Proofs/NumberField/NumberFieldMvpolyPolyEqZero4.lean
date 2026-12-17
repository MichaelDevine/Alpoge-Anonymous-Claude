import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero10
import Proofs.NumberField.NumberFieldMvpolyMatrix74

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module NumberField Height MvPolynomial

variable {K : intermediateFieldDef_13} [NumberField K] {A : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g k m n B : ℕ}
    {F : AuxNs4899 A e g}
  {X : aux_sym_280 g k (AuxNs3789 A (e.comp (algebraMap K aux_sym_7787))) (ringHomSubgroupDef (e '' K))} {ω c : ℂ}

theorem eq_zero_of_finrank_complex_lem (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128)
    (aux_sym_1685 : numberFieldRingHomComplexDef_6)
    (aux_sym_4036 : submoduleComplexDef_5) (cover : F.AuxNs151 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (aux_sym_4978 : ∀ z ∈ K, ringHomPrimeDef_8 n z) (good : auxDef_3244 g n A) (c₀ : c ≠ 0)
      (h : X.AuxNs55 (auxDef_9565 g k) B ω)
    (low : ∀ b, X.AuxNs5471 (auxDef_9565 g k) B (c • X.aux_decl_183 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (auxDef_9565 g k • x) = 0 → σ (c * X.aux_decl_183 b x) = c * X.aux_decl_183 b x)
    (hD : auxDef_6211 b n k B + n * B * (2 * auxDef_9565 b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : AuxNs5881 g k m, C.AuxNs91 K n ∧
      C.aux_sym_270 ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.AuxNs566 A ∧ (∀ a, X.map (aux_sym_1429 (auxDef_12637 a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, aux_sym_296 (16 * k) X.Ω (aux_decl_185 (aux_sym_608 g k) (auxDef_12637 l)) a = c⁻¹ * e
          (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : auxDef_9565 g k ≠ 0 := by
    unfold auxDef_9565 auxDef_1742
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    aux_sym_280.complex_le_lem_25 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.aux_exists_lem_33
  obtain ⟨A', ch, iso, origin, points⟩ :=
    aux_lem_5303 frames linear cover s model fun i => (hψ i).aux_sym_4310
  have zero : X.map (auxDef_9565 g k • 0) = 0 := by simp
  choose o ho using fun i =>
    alg_hom_mem_of_ring_hom_complex_lem (K := K) e ((hψ i).low 0 zero).aux_lem_21 fun σ => by
    simpa using s.aux_sym_2455 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := aux_le_lem_9293 (N := 16 * k) (by omega) hg
  have T₀ : aux_sym_608 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (auxDef_9565 g k • aux_decl_185 (aux_sym_608 g k) l) = 0 := by
    rw [aux_decl_185, show auxDef_9565 g k = k * aux_sym_608 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (aux_sym_608 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, aux_sym_2076, mem⟩ := number_field_finrank_le_of_ring_hom_lem e h.low.aux_lem_21 h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.aux_le_lem_4889 (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).aux_lem_21 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).aux_lem_21 fun σ q =>
    ((s.aux_sym_2455 σ i).aux_sym_3559 M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.aux_lem_11871 M₀ dvd_rfl h hψ
  have t0 : aux_decl_185 (ν := Fin g) (aux_sym_608 g k) 0 = 0 := by ext <;> simp [aux_decl_185, aux_sym_1429]
  have aux_sym_9136 (a : auxDef_246 (Fin g) 8) (a') (q : auxDef_12637 a' = (2 * k) • auxDef_12637 a) :
    e (w 0 a') = c * aux_sym_1156 8 X.Ω a := by
    have : auxDef_9866 a' = auxDef_9866 a := by
      rw [aux_eq_lem_14743, aux_eq_lem_14743, q,
        ← natCast_zsmul, aux_eq_lem_14980, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, aux_eq_lem_15779 X.aux_sym_5808, aux_decl_655, auxDef_850, aux_eq_lem_15405,
      aux_sym_1156, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : auxDef_246 (Fin g) 8 =>
    (⟨_, aux_sym_9136 a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [auxDef_12637])⟩ : ∃ y, e y = c * aux_sym_1156 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : auxDef_246 (Fin g) (16 * k * aux_sym_608 g k) =>
    aux_decl_185 (aux_sym_608 g k) (auxDef_12637 l)
  have col (a) (d : AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 a)) :
    (e ∘ fun l => w (auxDef_12637 l) a) = c • R (X.aux_decl_183 a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [aux_eq_lem_15779 X.aux_sym_5808, aux_sym_280.aux_decl_183, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (auxDef_12637 l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_7787) (z : Fin m → aux_sym_7787) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : AuxNs352 e y (aux_sym_1156 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : auxDef_246 (Fin g) (16 * k * aux_sym_608 g k)) (a : auxDef_246 (Fin g) k)
    (ha : X.map (aux_sym_1429 (auxDef_12637 a)) = 0) (t)
      (q : auxDef_12637 l = (4 * aux_sym_608 g k) • (auxDef_12637 a + k • t)) (i j)
        (γ : auxDef_1946 K)
      (p : ∀ P : algHomDef_172 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (auxDef_12637 l) / v j (auxDef_12637 l)) = v i (auxDef_12637 l) / v j
        (auxDef_12637 l) := by
    have z (i) := cover.aux_decl_66 (s.aux_sym_2455 · i) (x := aux_sym_1429 (auxDef_12637 a + k • t)) (by
      rw [aux_eq_lem_5877, ← natCast_zsmul, aux_eq_lem_14980, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (auxDef_12637 l)).trans (congrArg _ (by
        rw [q, aux_decl_185, ← natCast_zsmul, aux_eq_lem_14980, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (aux_sym_1429 (auxDef_12637 a)) = 0}, fun l => w (auxDef_12637 l), y,
    fun i l => v i (auxDef_12637 l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [aux_sym_1429, auxDef_12637])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.aux_sym_5808, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((aux_sym_1685 K A e g F _ k n y hn k₀ cover.exp_lem_55 rep).1 good).1, fun l a ha t q i j =>
        of_number_field_lem_78 hn aux_sym_4978 good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine submodule_mem_of_ring_hom_complex_lem e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (aux_sym_4036 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.aux_iff_lem_788 a).1 d, rfl⟩, col a d⟩))
    · rw [aux_sym_280.aux_decl_183, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine submodule_mem_of_ring_hom_complex_lem e (col a ((X.aux_iff_lem_788 a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.aux_sym_2770 a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := AuxNs6166.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).aux_lem_157) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.aux_eq_zero_lem_1360 X.aux_sym_5808 (.mul_right (by decide) _) T₀ (by
      simp [aux_sym_608]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (aux_sym_9136 a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have aux_sym_7269 : (m ^ auxDef_1742 g (16 * k)) ^ 2 *
      (aux_decl_888 B (auxDef_1742 g (16 * k) * aux_decl_888 B B) + 1) *
        finrank ℚ K ≤ auxDef_6211 b n k B := by
      rw [auxDef_6211, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold aux_decl_888
        gcongr
    have small : m ≤ auxDef_6211 b n k B ∧ n ≤ auxDef_6211 b n k B ∧
      aux_decl_888 B B ≤ auxDef_6211 b n k B := by
      have := Nat.le_mul_of_pos_right (aux_decl_888 B B) (two_pos.trans_le hn)
      unfold auxDef_6211
      omega
    have aux_sym_5807 : aux_sym_608 g k ≤ auxDef_9565 b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (aux_sym_2076.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_5807 _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans aux_sym_7269)))
    have hB : auxDef_6211 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : AuxNs4488 D (e z)) := aux_lem_4669 (algebraMap L aux_sym_7787) ⟨z, p⟩ deg
      ((AuxNs4488.aux_le_lem_4823 (i := e.comp (algebraMap L aux_sym_7787)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ aux_lem_4669 (algebraMap K aux_sym_7787) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((aux_sym_7269.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine AuxNs5881.AuxNs566.aux_lem_7345 ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.aux_sym_3218 s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.finrank_card_ne_zero_of_number_field_lem M₀ dvd_rfl h hψ (e.comp (algebraMap K aux_sym_7787))
      (fun _ => alg_hom_mem_of_ring_hom_complex_lem e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination aux_sym_7787 fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial AuxNs852

variable {K : intermediateFieldDef_13} {e : aux_sym_7787 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : AuxNs852 g q m C (ringHomSubgroupDef (e '' K))} {Y' : AuxNs852 g q m' C'
    (ringHomSubgroupDef (e '' K))} {c : AuxNs5881 g k m}
  {c' : AuxNs5881 g k m'}

private theorem aux_lem_3257 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R')
    (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j,
      y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((AuxNs3220.sum_iff_of_ring_hom_lem φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_eq_lem_549 {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β]
    (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem aux_lem_9818 {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : auxDef_246 (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), auxDef_12637 l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := aux_eq_lem_2996 (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show auxDef_12637 (0 : auxDef_246 (Fin g) s) = 0 from rfl, zero_add, zero_add,
    natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem aux_eq_lem_15876 (l : auxDef_13180 g k) :
    auxDef_4250 l = ((16 * aux_sym_608 g k : ℕ) : ℝ)⁻¹ • aux_sym_1429 (auxDef_12637 l) := by
  rw [auxDef_4250, aux_decl_185, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem aux_eq_lem_7950 (k₀ : k ≠ 0) (l : auxDef_13180 g k) : ∃ l' : auxDef_13180 g k,
    (∃ t, auxDef_12637 l' = 2 • (auxDef_12637 l + (8 * k * aux_sym_608 g k) • t)) ∧
      ∀ {m C} [AddCommGroup C] {Γ}
      (Y : AuxNs852 g q m C Γ), q ∣ k →
        Y.cover.map (auxDef_4250 l') = Y.cover.map (2 • auxDef_4250 l) := by
  obtain ⟨l', t, h⟩ := aux_lem_9818 (s := 16 * k * aux_sym_608 g k)
    (by have := aux_ne_zero_lem_364 (g := g) k₀; positivity) (2 • auxDef_12637 l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [aux_eq_lem_3113 k₀ hq h, aux_eq_lem_15876, two_smul, two_smul, aux_eq_lem_5877, smul_add]

variable {U : auxDef_5114 (Fin g) ≃ₗ[ℝ] auxDef_5114 (Fin g)}

private theorem AuxNs852.AuxNs6401.congr {U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)}
    (h : Y.AuxNs6401 Y' U) {a b : auxDef_5114 (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem AuxNs852.AuxNs6401.aux_lem_143 {U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)}
    (h : Y.AuxNs6401 Y' U) {a : auxDef_5114 (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def aux_sym_1882 (k : ℕ) (U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)) :
    Set (auxDef_13180 g k × auxDef_13180 g k) :=
  {p | (16 * aux_sym_608 g k) • Y.cover.map (auxDef_4250 p.1) = 0 ∧
    Y'.cover.map (U (auxDef_4250 p.1)) = Y'.cover.map (auxDef_4250 p.2)}

private theorem aux_eq_lem_8498 (h : Y.AuxNs6401 Y' U) (h' : Y'.AuxNs6401 Y U.symm) :
    Prod.swap ⁻¹' aux_sym_1882 Y Y' k U = aux_sym_1882 Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.aux_lem_143 hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.aux_lem_143 hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem of_linear_map_lem_19 (v : c.AuxNs91 K n) (dvd : q ∣ k) (t : Y.AuxNs1323 e c)
    (t' : Y'.AuxNs1323 e c')
    {U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)} (h : Y.AuxNs6401 Y' U) (aux_sym_4531 : ∃ G,
      Y.auxDef_8468 Y' d (Y.aux_sym_38 Y' U) G) :
    c.AuxNs2020 c' q d (aux_sym_1882 Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := aux_ne_zero_lem_364 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * aux_sym_608 g k) • Y.cover.map (auxDef_4250 l) = 0 := by
      rw [← map_nsmul, aux_eq_lem_15876, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by
        positivity), hx,
        show aux_sym_1429 (q • x) = q • aux_sym_1429 x from map_nsmul (auxDef_1591 g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := aux_eq_lem_2657 k₀ dvd (h.aux_lem_143 z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := aux_sym_4531
  choose w hw using fun i => AuxNs6881 (hG i)
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  have origin : ∀ i, Y.aux_sym_9165 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.aux_sym_9165, aux_eq_lem_15876,
      show auxDef_12637 (0 : auxDef_13180 g k) = 0 from rfl,
      aux_eq_zero_lem_1519, smul_zero]
  obtain ⟨y, hy, y₀⟩ := aux_lem_3257 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ aux_sym_1882 Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (auxDef_4250 p.1) (auxDef_4250 p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.aux_sym_9165, t'.aux_sym_9165] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_eq_lem_549 _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_eq_lem_549 _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_eq_lem_549 _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.aux_sym_9165 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by
    rwa [sum_eq_lem_549 _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_eq_lem_549 _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_eq_lem_549 _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2,
      sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem aux_lem_10862 (t : Y.AuxNs1323 e c) {s : RingAut aux_sym_7787}
    {σ : ringHomSubgroupDef (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : auxDef_13180 g k}
    (h : Y.action σ (Y.cover.map (auxDef_4250 l)) = Y.cover.map (auxDef_4250 l')) :
      c.aux_sym_9908 s l l' := by
  obtain ⟨a, ha⟩ := complex_iff_lem_9.1 h
  simp only [t.aux_sym_9165, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem AuxNs5881.of_linear_map_lem_5 (v : c.AuxNs91 K n) (v' : c'.AuxNs91 K n') (dvd : q ∣ k)
    (t : Y.AuxNs1323 e c)
    (t' : Y'.AuxNs1323 e c') {U : auxDef_5114 (Fin g) ≃ₗ[ℝ] auxDef_5114 (Fin g)} (h : Y.AuxNs6401 Y' U)
      (h' : Y'.AuxNs6401 Y U.symm)
    (aux_sym_4531 : ∃ G, Y.auxDef_8468 Y' d (Y.aux_sym_38 Y' U) G) (h_step_28288 : ∃ G,
      Y'.auxDef_8468 Y d (Y'.aux_sym_38 Y U.symm) G) :
    c.aux_decl_673 c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := aux_ne_zero_lem_364 (g := g) k₀
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  refine ⟨aux_sym_1882 Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_,
    of_linear_map_lem_19 v dvd t t' h aux_sym_4531, ?_⟩
  · have z : auxDef_4250 (0 : auxDef_13180 g k) = 0 := by
      rw [aux_eq_lem_15876, show auxDef_12637 (0 : auxDef_13180 g k) = 0 from rfl, aux_eq_zero_lem_1519,
        smul_zero]
    simp [aux_sym_1882, z]
  · obtain ⟨l, h₁, h₂⟩ := aux_eq_lem_7950 (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := aux_eq_lem_7950 (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_10 e s.1
    let τ : ringHomSubgroupDef (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * aux_sym_608 g k) • Y.action τ (Y.cover.map (auxDef_4250 p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := aux_eq_lem_2657 k₀ dvd z
    obtain ⟨l', hl'⟩ := aux_eq_lem_2657 k₀ dvd (h.aux_lem_143 (hl ▸ z))
    have act := h.action τ (16 * aux_sym_608 g k) _ _ (by
      positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, aux_lem_10862 t hσ hl.symm,
      aux_lem_10862 t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [aux_eq_lem_8498 h h']
    exact of_linear_map_lem_19 v' dvd t' t h' h_step_28288

end AuxNs4304

end
