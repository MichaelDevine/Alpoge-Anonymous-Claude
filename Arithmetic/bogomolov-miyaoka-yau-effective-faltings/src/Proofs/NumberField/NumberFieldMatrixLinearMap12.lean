import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix17
import Proofs.Scheme.SchemeNumberFieldValuation2

open aux_sym_4781 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex Filter Topology

def numberFieldDef_60 : Prop :=
  ∀ g ≠ 0, ∃ (K : intermediateFieldDef_13) (_ : NumberField K) (A : SchemeStruct7 K) (w : auxDef_10727 K),
  auxDef_10826 A = g ∧ ¬ auxDef_2373 A w

open Cardinal in
private theorem ring_hom_complex_nonempty_of_prime_lem (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  have le : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans_eq (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ aleph0_lt_continuum)
    (Cardinal.eq.1 (mk_complex.trans
    (le_antisymm ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)) ?_)))
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le le aleph0_le_continuum)

variable {τ : ℂ} (j : ℂ →+* PadicAlgCl 3)

private theorem norm_eq_lem_137 (r : ℚ) : ‖j (complexExpDef_7 r)‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * r.den) (by positivity)).1 ?_
  rw [← norm_pow, ← map_pow, ← zpow_natCast, ← eq_of_complex_lem_295, eq_of_complex_lem_233 (t := 0) r.num,
    aux_eq_lem_15405, map_one, norm_one]
  rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]
  push_cast
  ring

noncomputable def complexDef_543 (τ : ℂ) (r : ℕ) (m n : ℤ) : ℂ :=
  matrixComplexDef_110 (diagonal fun _ : Unit => τ) (fun _ => m / (2 * r), fun _ => n / (2 * r))

theorem sum_eq_lem_211 (h : 0 < τ.im) (ne : ∀ s t, aux_sym_8482 s t ≠ aux_sym_8482 1 1 →
    aux_decl_943 s t τ ≠ 0) (x : auxDef_5114 Unit) :
    4 * matrixComplexDef_110 (diagonal fun _ => τ) ((1 / 2 : ℝ) • x) ^ 4 = ∑ b ∈ [(0, 0), (0, 1),
      (1, 0)].toFinset, aux_decl_943 b.1 b.2 τ ^ 3 *
      (aux_sym_296 2 (diagonal fun _ => τ) x (aux_sym_8482 b.1 b.2) + aux_sym_296 2 (diagonal fun _ =>
        τ) (-x) (aux_sym_8482 b.1 b.2)) := by
  have h₁ := aux_lem_29866 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := aux_eq_zero_lem_705 h
  obtain ⟨c, hc, hc'⟩ := complex_card_eq_lem_3 h₁
  have sum : ∀ f : auxDef_246 Unit 2 → ℂ, ∑ b,
    f b = f (aux_sym_8482 0 0) + f (aux_sym_8482 0 1) + (f (aux_sym_8482 1 0) + f (aux_sym_8482 1 1)) := fun f => by
    rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have p : complexExpDef_7 1 = -1 := by simpa using aux_eq_lem_11303 1
  have m : complexExpDef_7 (-1) = -1 := by simpa using aux_eq_lem_11303 (-1)
  have k : ∀ s t, aux_sym_8482 s t ≠ aux_sym_8482 1 1 → c (aux_sym_8482 s t) = 2 * aux_decl_943 s t τ ^ 3 := fun s t o => by
    have := hc' (aux_sym_8482 s t)
    simp only [sum, ← aux_decl_943.eq_1, e₁] at this
    refine mul_right_cancel₀ (ne s t o) (this.trans ?_)
    fin_cases s <;> fin_cases t <;> simp [auxDef_850, aux_sym_8482, auxDef_9866, aux_sym_1429,
      auxDef_12637, dotProduct, aux_eq_lem_15405, p, m] at o ⊢
    exacts [by linear_combination -e₂, by linear_combination e₂, by linear_combination e₂]
  have a := hc x
  have b := hc (-x)
  rw [smul_neg, aux_eq_lem_2197] at b
  rw [sum, k 0 0 (by decide), k 0 1 (by decide), k 1 0 (by decide)] at a b
  rw [eq_of_matrix_complex_lem_60 h₁] at b
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unique] at a b
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map, List.sum_cons, List.sum_nil]
  push_cast at a b
  linear_combination (a + b) / 2

theorem norm_le_lem_61 (h : 0 < τ.im) (n₁ : aux_decl_943 1 0 τ ≠ 0) (small : ‖j (aux_decl_943 1 0 τ)‖ < ‖j
    (aux_decl_943 0 0 τ)‖) (k : ℕ)
    (m n : ℤ) : ‖j (complexDef_543 τ (2 ^ k) m n)‖ ≤ ‖j (aux_decl_943 0 0 τ)‖ ∧
      (Odd m → ‖j (complexDef_543 τ (2 ^ k) m n)‖ < ‖j (aux_decl_943 0 0 τ)‖) := by
  have h₁ := aux_lem_29866 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := aux_eq_zero_lem_705 h
  have pos := (norm_nonneg _).trans_lt small
  have eq : ‖j (aux_decl_943 0 1 τ)‖ = ‖j (aux_decl_943 0 0 τ)‖ :=
    (pow_left_inj₀ (norm_nonneg _) pos.le four_ne_zero).1 (by
    rw [← norm_pow, ← norm_pow]
    refine aux_sym_9762.norm_eq_lem_107 ?_
    rw [← map_pow, ← map_pow, ← map_sub, sub_eq_of_eq_add e₂, map_pow, map_pow, norm_pow, norm_pow]
    gcongr)
  induction k generalizing m n with
  | zero =>
    obtain ⟨s, a, rfl⟩ : ∃ (s : Fin 2) (a : ℤ), m = s + 2 * a :=
      ⟨⟨(m % 2).toNat, by omega⟩, m / 2, by simp; omega⟩
    obtain ⟨t, b, rfl⟩ : ∃ (t : Fin 2) (b : ℤ), n = t + 2 * b :=
      ⟨⟨(n % 2).toNat, by omega⟩, n / 2, by simp; omega⟩
    have e : complexDef_543 τ (2 ^ 0) (s + 2 * a) (t + 2 * b) = complexExpDef_7
      (a * b - (a * (t : ℕ) - b * (s : ℕ)) / 2 : ℚ) * aux_decl_943 s t τ := by
      rw [complexDef_543, show (_, _) = auxDef_9866 (aux_sym_8482 s t) + aux_sym_1429 (fun _ => a,
        fun _ => b) by
        ext <;> simp [auxDef_9866, aux_sym_8482, aux_sym_1429] <;> ring,
          complex_eq_lem_394 h₁, ← aux_eq_lem_11303, ← eq_of_complex_lem_1045, aux_decl_943]
      congr 2
      simp [auxDef_850, auxDef_9866, aux_sym_8482, aux_sym_1429, dotProduct]
      ring
    rw [e, map_mul, norm_mul, norm_eq_lem_137, one_mul]
    fin_cases s <;> fin_cases t <;> simp [eq, e₁, small, small.le, pos, pos.le]
  | succ k ih =>
    have two : (2 : ℝ) ^ k ≠ 0 := by positivity
    have value : ∀ (m n : ℤ) s t, ‖j (aux_sym_296 2 (diagonal fun _ => τ) (fun _ => m / (2 * 2 ^ k),
      fun _ => n / (2 * 2 ^ k))
        (aux_sym_8482 s t))‖ = ‖j (complexDef_543 τ (2 ^ k) (m + (s : ℕ) * 2 ^ k) (n + (t : ℕ) * 2 ^ k))‖ :=
          fun m n s t => by
      rw [aux_eq_lem_15779 h₁, aux_decl_655, map_mul, norm_mul, complexDef_543]
      convert one_mul _ using 2
      · refine .trans ?_ (norm_eq_lem_137 j (((s : ℕ) * n - (t : ℕ) * m) / (4 * 2 ^ k)))
        congr 3
        simp [auxDef_850, auxDef_9866, aux_sym_8482, dotProduct]
        ring
      · congr 2
        ext <;> simp [auxDef_9866, aux_sym_8482] <;> field_simp
    have e := congrArg (‖j ·‖) (sum_eq_lem_211 h (by
      simp only [Fin.forall_fin_two]
      exact ⟨⟨fun _ => (map_ne_zero j).1 (norm_pos_iff.1 pos), fun _ =>
        (map_ne_zero j).1 (norm_pos_iff.1 (eq ▸ pos))⟩,
        fun _ => n₁, fun o => (o rfl).elim⟩) (fun _ => m / (2 * 2 ^ k), fun _ => n / (2 * 2 ^ k)))
    have four : ‖(4 : PadicAlgCl 3)‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 4)
      (not_lt.1 (mt (AuxNs43.norm_iff_lem_4 (n := 4)).1 (by decide)))
    rw [show (1 / 2 : ℝ) • _ = ((fun _ => m / (2 * (2 ^ (k + 1) : ℕ)), fun _ =>
      n / (2 * (2 ^ (k + 1) : ℕ))) : auxDef_5114 Unit) by
      ext <;> simp <;> ring, ← complexDef_543, show -_ = ((fun _ => (-m : ℤ) / (2 * 2 ^ k), fun _ =>
        (-n : ℤ) / (2 * 2 ^ k)) :
        auxDef_5114 Unit) by ext <;> simp [neg_div], List.sum_toFinset _ (by decide)] at e
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, map_add, map_mul, map_pow,
      map_ofNat, norm_mul,
      norm_pow, four, one_mul] at e
    have le := fun s t => aux_sym_9762.norm_le_lem_205 ((value m n s t).trans_le (ih _ _).1)
      ((value (-m) (-n) s t).trans_le (ih _ _).1)
    have lt := fun (o : Odd m) t =>
      aux_sym_9762.norm_lt_lem_24 ((value m n 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
      ((value (-m) (-n) 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
    refine ⟨le_of_pow_le_pow_left₀ four_ne_zero pos.le (e.trans_le (aux_sym_9762.norm_le_lem_205 ?_
      (aux_sym_9762.norm_le_lem_205 ?_ ?_))),
      fun o => lt_of_pow_lt_pow_left₀ 4 pos.le (e.trans_lt (aux_sym_9762.norm_lt_lem_24 ?_
        (aux_sym_9762.norm_lt_lem_24 ?_ ?_)))⟩ <;>
      rw [norm_mul, norm_pow, pow_succ _ 3]
    exacts [by gcongr; exact le _ _, by rw [eq]; gcongr; exact le _ _, by gcongr; exact le _ _,
      by gcongr; exact lt o _, by rw [eq]; gcongr; exact lt o _,
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by gcongr) (le _ _) (by positivity) pos]

theorem aux_lem_26973 : ∃ τ : ℂ, 0 < τ.im ∧ IsAlgebraic ℚ (aux_decl_943 1 0 τ / aux_decl_943 0 0 τ) ∧
    aux_decl_943 1 0 τ / aux_decl_943 0 0 τ ≠ 0 ∧ ‖j (aux_decl_943 1 0 τ / aux_decl_943 0 0 τ)‖ < 1 := by
  obtain ⟨u, ⟨alg, u₀⟩, hu⟩ :=
    (complex_lem_296.sdiff_finite (Set.finite_singleton 0)).inter_nhds_nonempty
    (interior_mem_nhds.2 nhds_lt_lem)
  have t₁ := (tendsto_const_nhds (x := u)).div ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (x := (3⁻¹ : ℂ))
    (by norm_num)).const_add 1) (by simp)
  have t₂ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    ((AuxNs43.norm_iff_lem_4 (p := 3) (n := 3)).2 dvd_rfl))
  have t₃ := ((t₂.const_mul (j u)).div (t₂.add_const 1) (by simp)).norm
  rw [add_zero, div_one] at t₁
  obtain ⟨m, ⟨τ, h, e⟩, lt⟩ := ((t₁.eventually (mem_interior_iff_mem_nhds.1 hu)).and
    (t₃.eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp)))).exists
  have ne : ((3 ^ m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  replace e : aux_decl_943 1 0 τ / aux_decl_943 0 0 τ = u * (3 ^ m : ℕ) / (3 ^ m + 1 : ℕ) := e.trans (by
    push_cast at ne ⊢
    simp only [Pi.div_apply, inv_pow]
    field_simp)
  refine ⟨τ, h, ?_⟩
  rw [e]
  exact ⟨(alg.mul (isAlgebraic_natCast _)).mul (isAlgebraic_natCast _).inv,
    div_ne_zero (mul_ne_zero u₀ (by simp)) ne, by simpa [map_ofNat] using lt⟩

theorem number_field_exp_exists_of_matrix_lem {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs628 Ω)
    (key : ∀ M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AuxNs4635 g M L),
        z.Ω = Ω) (e : auxDef_6726 →+* ℂ) :
    ∃ (K : intermediateFieldDef_13) (_ : NumberField K) (A : SchemeStruct7 K) (F : AuxNs4899 A e g),
      AuxNs769 F.exp.ker Ω 1 := by
  obtain ⟨Λ, hΛ, k⟩ := ring_hom_complex_iff_lem_11 h
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  have tor : AuxNs1904 e Λ (matrixComplexDef_132 4 _) :=
    ⟨k.diff, k.ne, k.inj, k.aux_sym_8220, k.aux_sym_1588, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, aux_sym_10967] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ :=
      aux_lem_23505 g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => AuxNs92.eq_of_ring_hom_complex_lem_75 e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : aux_decl_185 (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [aux_decl_185, aux_eq_lem_14980, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show aux_sym_296 4 _ _ = auxDef_6720 4 _ a from funext fun b =>
      aux_eq_lem_15779 h _ b, h.aux_eq_lem_5758,
      ← eq_inv_smul_iff₀ (ne_zero_of_complex_lem_14 _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := number_field_exists_lem_3 tor
  obtain rfl : auxDef_10826 ⟨A.X, A.grp, A.proper, A.integral⟩ = g :=
    (hu.finrank_complex_eq_lem_4 tor).trans (by simp)
  obtain ⟨F⟩ := ((aux_lem_23764 K).2 ⟨A.X, A.grp, A.proper, A.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.complex_eq_of_alg_hom_lem_2 tor (w := F.exp) ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
  have mem : ∀ v, LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v ∈ F.exp.ker ↔ v ∈ auxDef_170 Ω :=
    fun v => by
    obtain ⟨a, rfl⟩ := P.surjective v
    have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = P (aux_sym_1429 (m ∘ .inl,
      m ∘ .inr)) := fun m => by
      rw [hP, fromCols_mulVec, one_mulVec]
      rfl
    rw [← hP] at hΛ
    rw [LinearMap.toMatrix'_mulVec]
    exact (Eq.congr_left ((hT _).trans (congrArg u (T.apply_symm_apply _)))).trans
      ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (aux_sym_10967.trans
        ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e₁ (Sum.elim l.1 l.2)).trans (congrArg P hl).symm⟩,
          fun ⟨m, hm⟩ => ⟨_, P.injective (hm.symm.trans (e₁ m))⟩⟩)))
  refine ⟨K, ‹_›, _, F, h, _, ?_, fun z => (mem z).1, fun z hz => nsmul_mem ((mem z).2 hz) 1⟩
  rw [LinearMap.det_toMatrix']
  exact T.symm.toLinearEquiv.isUnit_det'.ne_zero

theorem aux_lem_27268 : numberFieldDef_60 := by
  intro g g₀
  obtain ⟨j⟩ := (ring_hom_complex_nonempty_of_prime_lem 3).map RingEquiv.toRingHom
  obtain ⟨τ, h, alg, u₀, small⟩ := aux_lem_26973 j
  have key := fun M => number_field_eq_lem_6 h alg (fun e => by
    have := congrArg (‖j ·‖) (mul_right_cancel₀ u₀ (((pow_succ _ 4).symm.trans e).trans
      (one_mul _).symm))
    simp only [map_pow, norm_pow, map_one, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg _) small four_ne_zero).ne this) g (M := M)
  obtain ⟨n₁, n₀⟩ := div_ne_zero_iff.1 u₀
  rw [map_div₀, norm_div, div_lt_one (norm_pos_iff.2 ((map_ne_zero j).2 n₀))] at small
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : auxDef_6726 →+* ℂ := (IsAlgClosed.lift : auxDef_6726 →ₐ[ℚ] ℂ)
  obtain ⟨K, _, A, F, cover⟩ := number_field_exp_exists_of_matrix_lem (aux_lem_29866 h) key e
  obtain ⟨L, _, _, z, hz⟩ := key 8 (by decide) (by decide)
  obtain ⟨κ, aux_sym_6518, hκ⟩ := z.aux_sym_8965
  choose y hy using fun b => AuxNs92.eq_of_ring_hom_complex_lem_75 e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (z.y b)).algHom z.i.toRatAlgHom)
  rw [hz, show z.i ∘ z.y = e ∘ y from funext fun b => (hy b).symm] at hκ
  let E : aux_decl_879 (aux_sym_9762.idealAlgHomNormDef_2 ((j.comp e).comp (algebraMap K _))) :=
    ⟨3, j.comp e, fun _ => Iff.rfl⟩
  refine ⟨K, ‹_›, A, aux_sym_9762.idealAlgHomNormDef_2 ((j.comp e).comp (algebraMap K _)), F.dim_eq,
    fun good => ?_⟩
  obtain ⟨b, t, hb, b₀, le⟩ := ((F.aux_iff_lem_128 one_ne_zero cover ⟨κ, aux_sym_6518, hκ⟩
    (mt (aux_iff_lem_249 E 2).1 (show ¬ 3 ∣ 2 by decide))).1 good E).1 0 (1, 0)
  obtain ⟨c, c₀, hc⟩ := prod_lem_53 (ν := Fin g) h
  have value : ∀ b : auxDef_246 (Fin g) 8, ‖j κ‖ * ‖E.e (y b)‖ =
      ‖j c‖ * ∏ i, ‖j (complexDef_543 τ (2 ^ 2) ((auxDef_12637 b).1 i) ((auxDef_12637 b).2 i))‖ :=
        fun b => by
    rw [← norm_mul, ← norm_prod, ← norm_mul, ← map_prod, ← map_mul]
    refine congrArg (‖·‖) ((map_mul j _ _).symm.trans (congrArg j ((congrFun hκ b).symm.trans
      ((hc _).trans ?_))))
    norm_num [complexDef_543, auxDef_9866, auxDef_12637]
  replace le := mul_le_mul_of_nonneg_left le (norm_nonneg (j κ))
  have ne := mul_ne_zero (norm_ne_zero_iff.2 ((map_ne_zero j).2 aux_sym_6518)) (norm_ne_zero_iff.2
    ((map_ne_zero E.e).2 b₀))
  rw [value] at ne
  rw [value, value, mul_le_mul_iff_right₀ (norm_pos_iff.2 ((map_ne_zero j).2 c₀))] at le
  refine le.not_gt (Finset.prod_lt_prod_of_nonempty₀ (fun i hi => (norm_nonneg _).lt_of_ne'
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) i hi)) (fun i _ => ?_) ⟨⟨0, g₀.bot_lt⟩,
      Finset.mem_univ _⟩)
  refine ((norm_le_lem_61 j h n₁ small 2 _ _).2 ⟨t.1 i, by
    rw [hb]; simp [auxDef_12637, add_comm]⟩).trans_eq ?_
  simp [complexDef_543, aux_decl_943, aux_sym_8482, auxDef_9866, auxDef_12637]

end AuxNs4304
