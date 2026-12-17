import Proofs.Scheme.SchemeNumberFieldPolyMem

namespace AuxNs4304

open AuxNs2092.K Matrix Module NumberField Height SchemeGaloisNs MvPolynomial

variable {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k m n B : ℕ} {F : AuxNs4899 A e g}
  {X : aux_sym_280 g k (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (SchemeGaloisNs.aux_sym_34 (e '' K))} {ω c : ℂ} {ψ : Fin m → V (Fin g) → ℂ}

theorem aux_sym_280.AuxNs3886.aux_lem_11871 (s : X.AuxNs3886 ψ) {r M B' : ℕ} (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (h : X.AuxNs55 M B ω) (low : ∀ i, X.AuxNs5471 M B' (ψ i)) : ∃ S : List ((Fin r → Fin m) → aux_sym_4014), S.length ≤ m ^ r ∧
      (∀ Q ∈ S, ∀ μ, ∃ x : K, x = Q μ ∧
        logHeight₁ x ≤ ((m ^ r) ^ 2 * (aux_decl_888 B (r * B') + 1) * finrank ℚ K : ℕ)) ∧
      ∀ v, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ↔ v ∈ Submodule.span aux_sym_4014 {Q | Q ∈ S} := by
  obtain ⟨T, le, span, ind⟩ := exists_linearIndependent aux_sym_4014 {Q : (Fin r → Fin m) → aux_sym_4014 |
    (∀ x, ∑ μ, e (Q μ) * ∏ j, ψ (μ j) x = 0) ∧ ∀ μ, ∃ x : K, x = Q μ ∧
      logHeight₁ x ≤ ((m ^ r) ^ 2 * (aux_decl_888 B (r * B') + 1) * finrank ℚ K : ℕ)}
  obtain ⟨T, rfl⟩ := ind.setFinite.exists_finset_coe
  refine ⟨T.toList, T.length_toList.trans_le (ind.finset_card_le_finrank.trans_eq (by simp)),
    fun Q q => (le (Finset.mem_toList.1 q)).2, fun v => ?_⟩
  simp only [Finset.mem_toList]
  rw [show Submodule.span aux_sym_4014 {Q | Q ∈ T} = _ from span]
  refine ⟨fun z => by_contra fun o => ?_, fun q x => ?_⟩
  · obtain ⟨φ, φ₀, φ₁⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance
    have val (u) : e (φ u) = ∑ μ, e (u μ) * e (φ fun j => if μ = j then 1 else 0) := by
      rw [φ.pi_apply_eq_sum_univ, map_sum]
      simp only [smul_eq_mul, map_mul]
    obtain ⟨u, u₀, u₁, aux_sym_2424⟩ := s.finrank_card_ne_zero_of_number_field_lem_2 M₀ hM h low (e.comp (algebraMap K aux_sym_4014))
      (fun _ => alg_hom_mem_of_ring_hom_complex_lem e) z (val v ▸ (map_ne_zero e).2 φ₀)
    rw [Fintype.card_fin] at aux_sym_2424
    exact u₁ ((val fun μ => u μ).symm.trans ((map_eq_zero e).2 (φ₁.le ⟨_, Submodule.subset_span
      ⟨u₀, fun μ => ⟨_, rfl, aux_sym_2424 μ⟩⟩, rfl⟩)))
  · induction q using Submodule.span_induction with
    | mem _ h => exact h.1 x
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, Finset.sum_add_distrib, a, b]
    | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a]

theorem aux_sym_280.aux_le_lem_4889 {M : ℕ} (M₀ : M ≠ 0) (d : 16 * k ∣ M) (L : AuxStruct297) [NumberField L]
    (low : ∀ b x, X.map ((M * k) • x) = 0 → ∃ y ∈ L, e y = c * X.aux_decl_183 b x ∧ AuxNs4488 B (e y)) :
    ∃ (L' : AuxStruct297) (_ : NumberField L'), L ≤ L' ∧ finrank ℚ L' ≤ finrank ℚ L * (2 * M ^ 2) ∧
      ∀ l b, ∃ y ∈ L', e y = c * aux_sym_296 (16 * k) X.Ω (aux_decl_185 M l) b ∧ AuxNs4488 B (e y) := by
  have := NeZero.mk (ne_zero_of_dvd_ne_zero M₀ d)
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = ex (1 / M ^ 2) := ⟨ε (1 / M ^ 2), (hε _).trans (by simp)⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := e.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← eq_of_complex_lem_414,
      aux_sym_6445.eq_of_complex_lem_13 (t := 0) 1 (by push_cast; field_simp; ring), aux_sym_6445.aux_eq_lem_5043])
  obtain ⟨L', _, le, mem, deg, -⟩ := AuxNs5712.number_field_finrank_le_lem_18 (K := L) (by positivity) one
  refine ⟨L', ‹_›, le, deg, fun l b => ?_⟩
  obtain ⟨j, r, v⟩ := eq_of_matrix_complex_lem_154 X.aux_sym_5808 M₀ d l b
  obtain ⟨y, hy, q, a⟩ := low 0 (aux_sym_283 r) (by
    rw [aux_sym_6445.aux_sym_10726, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ M, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀), X.exponent])
  have p0 : aux_sym_283 (0 : aux_sym_6119 (Fin g) (16 * k)) = 0 := by ext <;> simp [aux_sym_283]
  have root : AuxNs4488 0 (e (ζ ^ j)) := ⟨L', _, _, e.comp (algebraMap L' aux_sym_4014), ⟨ζ, mem⟩ ^ j, by simp, by
    rw [logHeight₁_zpow, (mul_eq_zero.1 ((logHeight₁_pow _ (2 * M ^ 2)).symm.trans (by
      rw [show (⟨ζ, mem⟩ : L') ^ _ = 1 from Subtype.ext one, logHeight₁_one]))).resolve_left (by positivity)]
    simp⟩
  refine ⟨ζ ^ j * y, mul_mem (zpow_mem mem j) (le hy), ?_, by simpa only [map_mul, zero_add] using root.mul a⟩
  rw [map_mul, map_zpow₀, hζ, q, v, mul_left_comm, aux_sym_280.aux_decl_183, p0,
    if_pos (show AuxNs1177 _ _ from fun _ _ => ⟨0, by simp [sym]⟩)]
  simp [aux_sym_79, sym, aux_sym_6445.aux_eq_lem_5043, aux_sym_1156]

theorem aux_sym_280.aux_iff_lem_788 (b : aux_sym_6119 (Fin g) (16 * k)) : AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 b) ↔ ∀ a : aux_sym_6119 (Fin g) k,
    X.map (aux_sym_5846 (aux_sym_6445.up a)) = 0 → (k : ℤ) ∣ (aux_sym_6445.up b).1 ⬝ᵥ (aux_sym_6445.up a).2 - (aux_sym_6445.up b).2 ⬝ᵥ (aux_sym_6445.up a).1 := by
  have := NeZero.mk X.ne_zero
  have k₀ : (k : ℝ) ≠ 0 := NeZero.ne _
  have key (l) : (∃ n : ℤ, sym ((16 : ℝ) • aux_sym_283 b) (aux_sym_5846 l) = n) ↔ (k : ℤ) ∣ (aux_sym_6445.up b).1 ⬝ᵥ l.2 - (aux_sym_6445.up b).2 ⬝ᵥ l.1 := by
    rw [aux_sym_6445.aux_sym_10726, smul_smul, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_5543, show (16 : ℝ) * _ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun n => (inv_mul_eq_iff_eq_mul₀ k₀).trans (by norm_cast)
  refine ⟨fun h a o => (key _).1 (h _ o), fun h y o => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral y o
  obtain ⟨a, ha⟩ := aux_sym_6445.aux_sym_27 (m := k) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show aux_sym_6445.up (0 : aux_sym_6119 (Fin g) k) = 0 from rfl, zero_add, zero_add] at hq
  rw [hq, AddMonoidHom.mem_ker, aux_sym_6445.aux_lem_8507, aux_sym_6445.aux_eq_lem_10001, Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_add, X.exponent,
    add_zero] at o
  rw [key, hq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, add_sub_add_comm, ← smul_sub]
  exact (h a o).add (dvd_mul_right _ _)

def AuxNs5881.expDef_14 (C : AuxNs5881 g k m) (A : AuxNs4256 K) : Prop := (∃ (e : _) (F : AuxNs4899 A e g) (Ω : _),
  AuxNs769 F.exp.ker Ω k ∧ AuxNs352 e C.aux_sym_1156 (AuxNs4304.aux_sym_1156 8 Ω)) ∧ ∀ l, ∀ a ∈ C.classes, ∀ t,
    aux_sym_6445.up l = (4 * aux_sym_608 g k) • (aux_sym_6445.up a + k • t) → ∀ i j (s : AuxNs181 K),
      (∀ P : AuxStruct92 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 (C.value i l / C.value j l) = C.value i l / C.value j l

theorem aux_lem_11746 (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128) (aux_sym_1685 : numberFieldRingHomComplexDef_6)
    (aux_sym_4036 : submoduleComplexDef_5) (cover : F.AuxNs151 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n) (hK : finrank ℚ K ≤ n)
    (aux_sym_4978 : ∀ z ∈ K, ringHomPrimeDef_8 n z) (good : auxDef_3244 g n A) (c₀ : c ≠ 0) (h : X.AuxNs55 (auxDef_9565 g k) B ω)
    (low : ∀ b, X.AuxNs5471 (auxDef_9565 g k) B (c • X.aux_decl_183 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (auxDef_9565 g k • x) = 0 → σ (c * X.aux_decl_183 b x) = c * X.aux_decl_183 b x)
    (hD : auxDef_6211 b n k B + n * B * (2 * auxDef_9565 b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : AuxNs5881 g k m, C.AuxNs91 K n ∧ C.aux_sym_270 ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.AuxNs566 A ∧ C.expDef_14 A := by
  have k₀ := X.ne_zero
  have M₀ : auxDef_9565 g k ≠ 0 := by
    unfold auxDef_9565 auxDef_1742
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := aux_sym_280.complex_le_lem_25 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.aux_exists_lem_33
  obtain ⟨A', ch, iso, origin, points⟩ := aux_lem_5303 frames linear cover s model fun i => (hψ i).aux_sym_4310
  have zero : X.map (auxDef_9565 g k • 0) = 0 := by simp
  choose o ho using fun i => alg_hom_mem_of_ring_hom_complex_lem (K := K) e ((hψ i).low 0 zero).aux_lem_21 fun σ => by
    simpa using s.aux_sym_2455 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := aux_le_lem_9293 (N := 16 * k) (by omega) hg
  have T₀ : aux_sym_608 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (auxDef_9565 g k • aux_decl_185 (aux_sym_608 g k) l) = 0 := by
    rw [aux_decl_185, show auxDef_9565 g k = k * aux_sym_608 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (aux_sym_608 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀), X.exponent]
  obtain ⟨L₀, _, -, aux_sym_2076, mem⟩ := number_field_finrank_le_of_ring_hom_lem e h.low.aux_lem_21 h.orbit
  obtain ⟨L, _, le, deg, table⟩ := X.aux_le_lem_4889 (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).aux_lem_21 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).aux_lem_21 fun σ q =>
    ((s.aux_sym_2455 σ i).aux_sym_3559 M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.aux_lem_11871 M₀ dvd_rfl h hψ
  have t0 : aux_decl_185 (ν := Fin g) (aux_sym_608 g k) 0 = 0 := by ext <;> simp [aux_decl_185, aux_sym_5846]
  have aux_sym_9136 (a : aux_sym_6119 (Fin g) 8) (a') (q : aux_sym_6445.up a' = (2 * k) • aux_sym_6445.up a) : e (w 0 a') = c * aux_sym_1156 8 X.Ω a := by
    have : aux_sym_283 a' = aux_sym_283 a := by
      rw [aux_sym_6445.aux_sym_10726, aux_sym_6445.aux_sym_10726, q, ← natCast_zsmul, aux_sym_6445.aux_eq_lem_10001, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, aux_eq_lem_13289 X.aux_sym_5808, aux_sym_79, sym, aux_sym_6445.aux_eq_lem_5043, aux_sym_1156, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : aux_sym_6119 (Fin g) 8 => (⟨_, aux_sym_9136 a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [aux_sym_6445.up])⟩ : ∃ y, e y = c * aux_sym_1156 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k) => aux_decl_185 (aux_sym_608 g k) (aux_sym_6445.up l)
  have col (a) (d : AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 a)) : (e ∘ fun l => w (aux_sym_6445.up l) a) = c • R (X.aux_decl_183 a) :=
    funext fun l => (w₂ _ _).trans (by rw [aux_eq_lem_13289 X.aux_sym_5808, aux_sym_280.aux_decl_183, if_pos d]; rfl)
  have val (i) : (e ∘ fun l => v i (aux_sym_6445.up l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_4014) (z : Fin m → aux_sym_4014) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : AuxNs352 e y (aux_sym_1156 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k)) (a : aux_sym_6119 (Fin g) k) (ha : X.map (aux_sym_5846 (aux_sym_6445.up a)) = 0) (t)
      (q : aux_sym_6445.up l = (4 * aux_sym_608 g k) • (aux_sym_6445.up a + k • t)) (i j) (γ : AuxNs181 K)
      (p : ∀ P : AuxStruct92 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (aux_sym_6445.up l) / v j (aux_sym_6445.up l)) = v i (aux_sym_6445.up l) / v j (aux_sym_6445.up l) := by
    have z (i) := cover.aux_decl_66 (s.aux_sym_2455 · i) (x := aux_sym_5846 (aux_sym_6445.up a + k • t)) (by
      rw [aux_sym_6445.aux_lem_8507, ← natCast_zsmul, aux_sym_6445.aux_eq_lem_10001, Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (aux_sym_6445.up l)).trans (congrArg _ (by
        rw [q, aux_decl_185, ← natCast_zsmul, aux_sym_6445.aux_eq_lem_10001, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (aux_sym_5846 (aux_sym_6445.up a)) = 0}, fun l => w (aux_sym_6445.up l), y, fun i l => v i (aux_sym_6445.up l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [aux_sym_5846, aux_sym_6445.up])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.aux_sym_5808, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_, fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((aux_sym_1685 K A e g F _ k n y hn k₀ cover.exp_lem_55 rep).1 good).1, fun l a ha t q i j =>
        of_number_field_lem_78 hn aux_sym_4978 good.2 (fix l a ha t q i j)⟩, ?_, ?_, ⟨e, F, _, cover.exp_lem_55, rep⟩, fix⟩
  · rintro _ ⟨i, rfl⟩
    refine submodule_mem_of_ring_hom_complex_lem e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (aux_sym_4036 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.aux_iff_lem_788 a).1 d, rfl⟩, col a d⟩))
    · rw [aux_sym_280.aux_decl_183, if_neg d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine submodule_mem_of_ring_hom_complex_lem e (col a ((X.aux_iff_lem_788 a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.aux_sym_2770 a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := AuxNs6166.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).aux_lem_157) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.aux_eq_zero_lem_1360 X.aux_sym_5808 (.mul_right (by decide) _) T₀ (by simp [aux_sym_608]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (aux_sym_9136 a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have aux_sym_7269 : (m ^ auxDef_1742 g (16 * k)) ^ 2 * (aux_decl_888 B (auxDef_1742 g (16 * k) * aux_decl_888 B B) + 1) *
        finrank ℚ K ≤ auxDef_6211 b n k B := by
      rw [auxDef_6211, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold aux_decl_888
        gcongr
    have small : m ≤ auxDef_6211 b n k B ∧ n ≤ auxDef_6211 b n k B ∧ aux_decl_888 B B ≤ auxDef_6211 b n k B := by
      have := Nat.le_mul_of_pos_right (aux_decl_888 B B) (two_pos.trans_le hn)
      unfold auxDef_6211
      omega
    have aux_sym_5807 : aux_sym_608 g k ≤ auxDef_9565 b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D := (deg.trans (Nat.mul_le_mul (aux_sym_2076.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_5807 _)))).trans (hD ▸ le_add_right le_add_self)
    replace len := len.trans ((Nat.le_self_pow two_ne_zero _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans aux_sym_7269)))
    have hB : auxDef_6211 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : AuxNs4488 D (e z)) := aux_lem_4669 (algebraMap L aux_sym_4014) ⟨z, p⟩ deg
      ((AuxNs4488.aux_le_lem_4823 (i := e.comp (algebraMap L aux_sym_4014)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)), fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i => le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ aux_lem_4669 (algebraMap K aux_sym_4014) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((aux_sym_7269.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine AuxNs5881.AuxNs566.aux_lem_7345 ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.aux_sym_3218 s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.finrank_card_ne_zero_of_number_field_lem M₀ dvd_rfl h hψ (e.comp (algebraMap K aux_sym_4014))
      (fun _ => alg_hom_mem_of_ring_hom_complex_lem e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination aux_sym_4014 fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q => hz Q q) ((ker _).1 u₀))))

attribute [local irreducible] Computable in
theorem number_field_finrank_le_lem_33 {β : ℕ → ℕ} (hβ : Computable β) (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128)
    (covers : AuxNs295 β) (aux_sym_6539 : complexComputableDef_3 β) (aux_sym_1685 : numberFieldRingHomComplexDef_6) (aux_sym_6812 : numberFieldPrimeDef)
    (aux_sym_4036 : submoduleComplexDef_5) : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : AuxStruct297) [NumberField K] n (A : AuxNs4256 K),
      2 ≤ n → finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → auxDef_3244 (β n) n A →
        ∃ k m, ∃ c : AuxNs5881 (dim A) k m, c.AuxNs91 K n ∧ c.aux_sym_270 (H n) ∧ c.AuxNs566 A ∧ c.expDef_14 A := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, aux_sym_6539⟩ := aux_sym_6539
  have h₁ : Computable fun n => auxDef_9565 (β n) (k n).factorial := by
    unfold auxDef_9565 auxDef_1742
    fun_prop
  have h₂ : Computable fun n => B n (auxDef_9565 (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, auxDef_6211 (β n) n (k n).factorial
      (B n (auxDef_9565 (β n) (k n).factorial)) + n * B n (auxDef_9565 (β n) (k n).factorial) *
        (2 * auxDef_9565 (β n) (k n).factorial ^ 2) + B n (auxDef_9565 (β n) (k n).factorial) = D n :=
    ⟨_, AuxNs1944.aux_sym_7783.add (AuxNs1944.aux_sym_7783.add (computable_lem_392 hβ (by fun_prop) h₂) (AuxNs1944.aux_sym_7783.mul (AuxNs1944.aux_sym_7783.mul .id h₂)
      (AuxNs1944.aux_sym_7783.mul (.const 2) (AuxNs1944.aux_sym_7783.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd aux_sym_8326 ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) aux_sym_8326
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := aux_sym_6539 n (auxDef_9565 (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (auxDef_9565 (dim A) (k n).factorial) X (by unfold auxDef_9565 auxDef_1742; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (aux_le_lem_9293 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  exact ⟨_, aux_lem_11746 frames linear aux_sym_1685 aux_sym_4036 cover d₂ hn hK.1 ((aux_sym_6812 K n).2 fun p _ lt q =>
    lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans aux_sym_8326))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)⟩

theorem of_computable_lem_58 {β : ℕ → ℕ} (hβ : Computable β) (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128)
    (covers : AuxNs295 β) (aux_sym_6539 : complexComputableDef_3 β) (aux_sym_1685 : numberFieldRingHomComplexDef_6) (aux_sym_6812 : numberFieldPrimeDef)
    (aux_sym_4036 : submoduleComplexDef_5) : numberFieldFinrankComputableDef_3 β :=
  have ⟨H, hH, h⟩ := number_field_finrank_le_lem_33 hβ frames linear covers aux_sym_6539 aux_sym_1685 aux_sym_6812 aux_sym_4036
  ⟨H, hH, fun K _ n A a b c d => have ⟨k, m, C, p, q, r, _⟩ := h K n A a b c d; ⟨k, m, C, p, q, r⟩⟩

end AuxNs4304
