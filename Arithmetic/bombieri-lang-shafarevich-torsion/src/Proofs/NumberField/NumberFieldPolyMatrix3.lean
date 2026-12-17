import Proofs.NumberField.NumberFieldSubmoduleRingHom
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyMem
import Proofs.Polynomial.PolyMatrixDetIff
import Proofs.Polynomial.PolyMatrixRingHomIff

namespace AuxNs4304.AuxNs2639

open SchemeGaloisNs AuxNs2092.K

variable {n : ℕ} {K : AuxStruct297} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (auxDef_281 β δ))

omit [NumberField K] in
private theorem of_list_sum_lem {g k m : ℕ} {c : AuxNs5881 g k m} {A : AuxNs4256 K} (h : c.AuxNs566 A) {x : listDef_93}
    (origin : x.1 = List.ofFn c.origin) (aux_sym_1762 : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K)
    (aux_sym_4531 : ∀ y : Fin m → aux_sym_4014, (∀ Q ∈ c.aux_sym_4531, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) : AuxNs5676 x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨aux_sym_1762.1, aux_sym_1762.2, ch, p, fun y => (q y).trans (and_congr_right' (aux_sym_4531 y))⟩

omit [NumberField K] in
private theorem of_list_lem_32 {g k m j : ℕ} {c : AuxNs5881 g k m} {o : Fin m → Fin n → ℚ} {F : Fin j → _ → Fin n → ℚ}
    (origin : c.origin = auxDef_281 β ∘ o) (aux_sym_4531 : c.aux_sym_4531 = List.ofFn fun i => auxDef_281 β ∘ F i) (A : AuxNs4256 K)
    (h : c.AuxNs566 A) : AuxNs5676 ((listDef_63 o F).aux_decl_158 β) A := by
  refine of_list_sum_lem h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [aux_sym_4531, AuxNs2861.aux_decl_158, listDef_63, List.map_ofFn, List.forall_mem_ofFn_iff, Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by simp)

include table δ₀ int

theorem le_of_ring_hom_prime_lem_4 {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (aux_sym_6812 : ∀ z ∈ K, ringHomPrimeDef_8 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p), ν < p → ‖ι (2 * auxDef_281 β δ)‖ = 1) (b : ℕ) {H B : ℕ}
    (field : auxDef_7293 T H B fun _ => True) :
    (∀ x ∈ aux_sym_7596 T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : AuxNs5881 g k m, c.AuxNs91 K ν ∧
      c.aux_decl_507 K (2 * auxDef_281 β δ) ∧ c.AuxStruct145 K (3 * auxDef_281 β δ) ∧
        ∀ A : AuxNs4256 K, c.AuxNs566 A → AuxNs5676 (x.aux_decl_158 β) A) ∧
      ∀ g ≤ b, ∀ m (c : AuxNs5881 g k m), c.AuxNs91 K ν → c.aux_decl_507 K (2 * auxDef_281 β δ) →
        c.AuxStruct145 K (3 * auxDef_281 β δ) → c.aux_sym_270 H → 2 * aux_sym_608 g k ^ 2 ≤ H →
          ∃ x ∈ aux_sym_7596 T δ b k H B, ∀ A : AuxNs4256 K, c.AuxNs566 A → AuxNs5676 (x.aux_decl_158 β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : aux_sym_5890 f →+* aux_sym_4014} {κ : Fin n → aux_sym_5890 f} (h : ∀ i, φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = auxDef_281 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [auxDef_281, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : aux_sym_5890 f →+* aux_sym_4014} {κ : Fin n → aux_sym_5890 f} (h : ∀ i, φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [aux_sym_7596, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.ring_hom_eq_lem_46 table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ aux_sym_6812 (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, of_list_lem_32 (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, h_step_42506, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.ring_hom_eq_lem_46 table
  have M₀ : aux_sym_608 g k ≠ 0 := by simp [aux_sym_608, auxDef_1742, k₀]
  have : NeZero (16 * k * aux_sym_608 g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, aux_sym_10417⟩ := aux_eq_lem_1591
    (aux_le_lem_4119 g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by positivity)) valid.aux_sym_6334
  have pos : 0 < 2 * aux_sym_608 g k ^ 2 := by positivity
  obtain ⟨ζ, h_step_2934, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : AuxNs6547 H z) : ∃ u ∈ AuxNs2741.box T ((H + 1) ^ (3 * n)), auxDef_281 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, mem_of_sum_lem table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o aux_sym_1403 e₃ using fun i => coord (valid.aux_sym_1762.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.aux_sym_1762.2 _ (c.aux_sym_4531.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.aux_sym_4531.get_mem i, μ, rfl⟩)))
  have aux_sym_4531 : c.aux_sym_4531 = List.ofFn fun i => auxDef_281 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have aux_sym_1626 : aux_sym_2098 φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i, F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (AuxNs5881.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a => (aux_eq_lem_5677 ..).trans (aux_sym_10417 l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) aux_sym_4531.symm⟩
    obtain ⟨a', q⟩ : ∃ a' : aux_sym_6119 (Fin g) (16 * k), aux_sym_6445.up a' = (2 * k) • aux_sym_6445.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [aux_sym_6445.up, funext_iff]⟩
    rw [← z₂ a a' q, aux_sym_10417, q, smul_smul, auxDef_9145, aux_eq_lem_5677,
      show aux_sym_608 g k / 8 = aux_sym_608 g k / (16 * k) * (2 * k) by
      rw [aux_sym_608, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.aux_sym_4531.length), ⟨hg, le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, (o, F),
    ⟨⟨aux_sym_1403, mF⟩, s, hs, f, hf, κ, h_step_42506, split, ζ, h_step_2934, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    aux_lem_25674 real hκ (ne hκ) (num hκ δ ▸ int) ((iff_of_ring_hom_lem_14 real.injective).1 null) (aux_sym_1626.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, of_list_lem_32 (funext e₃).symm aux_sym_4531⟩
  all_goals rwa [aux_sym_1626, num hκ]

theorem le_of_ring_hom_prime_lem {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (aux_sym_6812 : ∀ z ∈ K, ringHomPrimeDef_8 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p), ν < p → ‖ι (2 * auxDef_281 β δ)‖ = 1) (b H : ℕ) :
    ∃ out ∈ aux_decl_239 T δ b k H, (∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : AuxNs5881 g k m, c.AuxNs91 K ν ∧
      c.aux_decl_507 K (2 * auxDef_281 β δ) ∧ c.AuxStruct145 K (3 * auxDef_281 β δ) ∧
        ∀ A : AuxNs4256 K, c.AuxNs566 A → AuxNs5676 (x.aux_decl_158 β) A) ∧
      ∀ g ≤ b, ∀ m (c : AuxNs5881 g k m), c.AuxNs91 K ν → c.aux_decl_507 K (2 * auxDef_281 β δ) →
        c.AuxStruct145 K (3 * auxDef_281 β δ) → c.aux_sym_270 H → 2 * aux_sym_608 g k ^ 2 ≤ H →
          ∃ x ∈ out, ∀ A : AuxNs4256 K, c.AuxNs566 A → AuxNs5676 (x.aux_decl_158 β) A := by
  have ex : ∃ B, auxDef_7293 T H B fun _ => True := (aux_lem_15580 table H).imp fun B ⟨s, a, f, b, κ, c, d⟩ =>
    ⟨s, a, f, b, κ, c, d, trivial⟩
  exact ⟨_, Part.mem_map _ (Nat.mem_rfind.2 ⟨by simpa using Nat.find_spec ex,
    fun h => by simpa using Nat.find_min ex h⟩),
    le_of_ring_hom_prime_lem_4 table δ₀ int k₀ nine aux_sym_6812 unit b (Nat.find_spec ex)⟩

end AuxNs4304.AuxNs2639
