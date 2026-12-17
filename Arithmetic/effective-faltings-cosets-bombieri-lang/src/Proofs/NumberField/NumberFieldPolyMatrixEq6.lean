import Proofs.Matrix.MatrixFinrankSubmodule12
import Proofs.NumberField.NumberFieldPolyMatrix12

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : aux_sym_5890 f →+* aux_sym_7787} {K : intermediateFieldDef_13}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n →
    aux_sym_5890 f}
  {ζ : aux_sym_5890 f}

theorem aux_eq_lem_12806 [DecidableEq aux_sym_7787] {N M t : ℕ} (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M)
    (hN : N ∣ M) (ht : M ≤ t)
    {ξ : aux_sym_7787} {w : auxDef_246 (Fin g) t → auxDef_246 (Fin g) N → aux_sym_7787} :
      (AuxNs4983 ξ (M := M) w → ∃ y : auxDef_246 (Fin g) M → aux_sym_7787,
      (∀ r, ∃ l b, y r = w l b) ∧ AuxNs2564 ξ y ∧ ∀ l b,
        w l b = aux_sym_201 ξ y (auxDef_12637 l) ((M / N) • auxDef_12637 b)) ∧
        ∀ y : auxDef_246 (Fin g) M → aux_sym_7787, AuxNs2564 ξ y →
          (∀ l b, w l b = aux_sym_201 ξ y (auxDef_12637 l) ((M / N) • auxDef_12637 b)) →
          AuxNs4983 ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, h_step_54887, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : auxDef_246 (Fin g) M) : aux_sym_7787 :=
      w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : aux_sym_1156 M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [aux_eq_lem_15779 h_step_54887, show auxDef_9866 (0 : auxDef_246 (Fin g) N) = 0 by
        ext <;> simp [auxDef_9866], eq_of_complex_lem_1005, aux_sym_1156,
          aux_eq_lem_14743]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (complex_iff_of_ring_hom_lem_4 hL h₄ e.injective he).2 ⟨Ω, h_step_54887, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, eq_of_matrix_complex_lem_182 hM hN h_step_54887, hy, aux_lem_30958, aux_eq_lem_5677, he]
  · obtain ⟨e, he⟩ := ring_hom_complex_iff_lem.1 (h.aux_lem_19334 hM)
    obtain ⟨Ω, h_step_54887, c, c₀, hc⟩ := (complex_iff_of_ring_hom_lem_4 hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, h_step_54887, c₀, fun l b => by
      rw [eq_of_matrix_complex_lem_182 hM hN h_step_54887, hc, aux_lem_30958, hw, aux_eq_lem_5677, he]⟩

theorem mem_of_ring_hom_prime_lem (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (auxDef_281 β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (aux_sym_6812 : ∀ z ∈ K,
      ringHomPrimeDef_8 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p), ν < p → ‖ι (2 * auxDef_281 β δ)‖ = 1)
    (real : AuxNs1843 (aux_decl_108 f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, AuxNs6547 H z → ∃ x ∈ finsetSumDef_4 f (AuxNs77.aux_sym_8086 B), φ x = z) :
    (∀ x ∈ aux_sym_10824 g k κ q T δ H B ζ, ∃ c, x.AuxNs6 φ β c ∧ c.AuxNs91 K ν ∧
      c.aux_decl_507 K (2 * auxDef_281 β δ) ∧
      c.AuxStruct145 K (3 * auxDef_281 β δ) ∧ c.AuxNs3805 (φ ζ) q R) ∧
      ∀ m (c : AuxNs5881 g k m), c.AuxNs91 K ν → c.aux_decl_507 K (2 * auxDef_281 β δ) →
        c.AuxStruct145 K (3 * auxDef_281 β δ) →
        c.AuxNs3805 (φ ζ) q R → c.aux_sym_270 H →
          ∃ x ∈ aux_sym_10824 g k κ q T δ H B ζ, ∀ A : SchemeStruct7 K, c.AuxNs566 A →
            AuxNs5676 (x.2.2.aux_decl_158 β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = auxDef_281 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [auxDef_281, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 :=
    fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have aux_sym_2072 {w} := aux_eq_lem_12806 (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * aux_sym_608 g k)
    (aux_le_lem_4119 g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [aux_sym_10824, finsetSumDef_106, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, aux_iff_lem_133, zero_add]
  refine ⟨?_, fun m c valid two three aux_sym_3124 small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ aux_sym_6812 (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, of_list_lem_32 (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      aux_sym_2072.2 _ ((iff_of_ring_hom_lem_14 real.injective).2 a.1.2) fun _ _ => aux_eq_lem_5677 ..⟩
  have : NeZero (16 * k * aux_sym_608 g k) := ⟨by simp [aux_sym_608, auxDef_1742, k₀]⟩
  obtain ⟨y', hy, null, aux_sym_10417⟩ := aux_sym_2072.1 aux_sym_3124.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ =>
    Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : AuxNs6547 H z) :
    ∃ u ∈ AuxNs77.finsetSumDef_95 T ((H + 1) ^ (3 * n)), auxDef_281 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, mem_of_sum_lem table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o aux_sym_1403 e₃ using fun i => coord (valid.aux_sym_1762.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.aux_sym_1762.2 _ (c.aux_sym_4531.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.aux_sym_4531.get_mem i, μ, rfl⟩)))
  have aux_sym_4531 : c.aux_sym_4531 = List.ofFn fun i => auxDef_281 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have aux_sym_1626 : aux_sym_2098 φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i,
    F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (AuxNs5881.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a =>
      (aux_eq_lem_5677 ..).trans (aux_sym_10417 l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) aux_sym_4531.symm⟩
    obtain ⟨a', u⟩ :
      ∃ a' : auxDef_246 (Fin g) (16 * k), auxDef_12637 a' = (2 * k) • auxDef_12637 a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by
        simp [auxDef_12637, funext_iff]⟩
    rw [← z₂ a a' u, aux_sym_10417, u, smul_smul, auxDef_9145, aux_eq_lem_5677,
      show aux_sym_608 g k / 8 = aux_sym_608 g k / (16 * k) * (2 * k) by
      rw [aux_sym_608, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.aux_sym_4531.length), ⟨le_add_self.trans (le_self_add.trans size),
    le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨aux_sym_1403, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (aux_sym_3124.exponent a ha), y, my,
      aux_lem_2444 real hκ ne (num δ ▸ int) ((iff_of_ring_hom_lem_14 real.injective).1 null)
        (aux_sym_1626.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, of_list_lem_32 (funext e₃).symm aux_sym_4531⟩
  all_goals rwa [aux_sym_1626, num]

omit [NumberField K] in
theorem ring_hom_eq_of_sum_lem (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * aux_sym_608 g k ^ 2 ≤ H) (field : auxDef_7293 T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → aux_sym_5890 f) (ζ : aux_sym_5890 f)
      (φ : aux_sym_5890 f →+* aux_sym_7787),
      AuxNs1843 (aux_decl_108 f B) φ ∧ (∀ i, φ (κ i) = β i) ∧
        (∀ z, AuxNs6547 H z → ∃ x ∈ finsetSumDef_4 f (AuxNs77.aux_sym_8086 B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * aux_sym_608 g k ^ 2) ∧
          finsetDef_200 (finsetIUnionDef_3 T δ g k q d H B) = finsetDef_373 (aux_decl_108 f B) κ q d
            (aux_sym_10824 g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * aux_sym_608 g k ^ 2 := by
    unfold aux_sym_608 auxDef_1742
    positivity
  have mem := mem_of_finset_lem_5 (S := finsetIUnionDef_3 T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, h_step_42506, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.ring_hom_eq_lem_46 table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot aux_sym_7787 (2 * aux_sym_608 g k ^ 2)
    obtain ⟨ζ, h_step_2934, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf,
      Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h_step_42506, h_step_2934⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.ring_hom_eq_lem_46 table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end AuxNs4304.AuxNs2639
