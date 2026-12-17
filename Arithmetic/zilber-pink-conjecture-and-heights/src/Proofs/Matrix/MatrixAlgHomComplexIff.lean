import Proofs.MvPolynomial.MvpolyMatrixDet74
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly11
import Proofs.NumberField.NumberFieldFinsetSum

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_956
open aux_sym_5167.aux_sym_6953 Matrix Complex

variable {g M : ℕ}

theorem aux_iff_lem_841 (hM : 0 < M) (a : ℤ) (c : ℕ) :
    (2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ M ∣ 4 * c ∧ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2 := by
  have hz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ t : ℕ, 4 * c = M * t → ((2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2) := by
    intro t ht
    have h1 : 4 * (c : ℤ) - M * a = M * (t - a) := by
      have : (4 * c : ℤ) = M * t := by exact_mod_cast ht
      rw [this]; ring
    rw [h1, ht, Nat.mul_div_cancel_left _ hM, mul_comm (2 : ℤ), mul_dvd_mul_iff_left hz]
    omega
  constructor
  · intro h
    have hd : M ∣ 4 * c := by
      obtain ⟨r, hr⟩ := h
      exact Int.natCast_dvd_natCast.1 ⟨a + 2 * r, by push_cast; linear_combination hr⟩
    obtain ⟨t, ht⟩ := hd
    exact ⟨⟨t, ht⟩, (key t ht).1 h⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    exact (key t ht).2 h

theorem iff_of_finset_lem_7 (hM : 0 < M) (T : Finset (aux_sym_6119 g M)) : finsetDef_151 T ↔ aux_sym_6091.finsetCardDef_52 T := by
  classical
  constructor
  · intro h
    refine ⟨card_eq_of_finset_lem_4 h, fun a => ?_⟩
    obtain ⟨c, hc, e⟩ := h.2.2.2 (show (fun i => (a i % 2).toNat) ∈ {e : aux_sym_6975 g → ℕ | ∀ i, e i < 2} from
      fun i => by show (a i % 2).toNat < 2; omega)
    refine ⟨c, hc, fun i => (aux_iff_lem_841 hM _ _).2 ⟨h.1 c hc i, ?_⟩⟩
    have : 4 * (c i : ℕ) / M % 2 = (a i % 2).toNat := congrFun e i
    rw [this]; omega
  · rintro ⟨hc, h⟩
    choose s hs aux_sym_446 using fun e : aux_sym_6975 g → Fin 2 => h fun i => ((e i : ℕ) : ℤ)
    have h1 : ∀ e i, M ∣ 4 * (s e i : ℕ) := fun e i => ((aux_iff_lem_841 hM _ _).1 (aux_sym_446 e i)).1
    have h2 : ∀ e i, 4 * (s e i : ℕ) / M % 2 = e i := fun e i => by
      have : ((4 * (s e i : ℕ) / M % 2 : ℕ) : ℤ) = ((e i : ℕ) : ℤ) % 2 := ((aux_iff_lem_841 hM _ _).1 (aux_sym_446 e i)).2
      have := (e i).2
      omega
    have hinj : Function.Injective s := fun e e' he => funext fun i => Fin.ext (by rw [← h2, ← h2, he])
    have h_step_5657 : Finset.univ.image s = T := by
      refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) ?_
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc'
        exact hs e
      · rw [Finset.card_image_of_injective _ hinj, hc]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum]
        rw [pow_add, ← mul_pow]; rfl
    have hsurj : ∀ c ∈ T, ∃ e, s e = c := fun c hc' => by
      rw [← h_step_5657] at hc'
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 hc'
      exact ⟨e, he⟩
    refine ⟨fun c hc' => ?_, fun c _ i => Nat.mod_lt _ two_pos, fun c hc' d hd hcd => ?_, fun e he => ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      exact h1 e
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      obtain ⟨e', rfl⟩ := hsurj d hd
      rw [show e = e' from funext fun i => Fin.ext (by rw [← h2, ← h2]; exact congrFun hcd i)]
    · exact ⟨s fun i => ⟨e i, he i⟩, hs _, funext fun i => h2 _ i⟩

theorem aux_lem_12419 (hA : AuxNs76) : aux_sym_6091.auxDef_7942 := fun g =>
  let ⟨M₀, h0, h⟩ := aux_lem_8631 hA g
  ⟨M₀, h0, fun M hM d => ⟨_, h M hM d, fun T => iff_of_finset_lem_5.trans (iff_of_finset_lem_7 hM T)⟩⟩

theorem aux_eq_lem_4515 [NeZero M] {τ : aux_sym_3628 g} (hτ : τ.IsSymm) (i : aux_sym_6119 g M) :
    ∃ n : ℕ, aux_sym_9136 M τ i = ex (1 / (8 * M ^ 2)) ^ n * AuxNs4304.aux_sym_1156 M τ (aux_sym_78 i) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨4 * (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) + ∑ j, ((aux_sym_78 i).1 j : ℕ) * ((aux_sym_78 i).2 j : ℕ)), ?_⟩
  rw [aux_eq_lem_4366, matrixComplexDef_138, AuxNs6580.eq_of_matrix_complex_lem_70 hτ, AuxNs4304.aux_sym_1156, AuxNs2092.K.aux_sym_4578, AuxNs6580.eq_of_matrix_complex_lem_128,
    AuxNs6580.aux_eq_lem_7998, zero_add, zero_add, ← mul_assoc, ← mul_assoc, aux_sym_165, ex, ex, AuxNs2092.K.ex, AuxNs2092.K.ex,
    ← exp_nat_mul, ← exp_add, ← exp_add, dotProduct_add]
  have e : AuxNs6580.complexDef_651 M (aux_sym_78 i) ⬝ᵥ AuxNs6580.complexDef_46 M (aux_sym_78 i) =
      ((∑ j, ((aux_sym_78 i).1 j : ℕ) * ((aux_sym_78 i).2 j : ℕ) : ℕ) : ℂ) / M ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [AuxNs6580.complexDef_651, AuxNs6580.complexDef_46]; field_simp
  rw [e]
  generalize (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) : ℕ) = S
  generalize (∑ j, ((aux_sym_78 i).1 j : ℕ) * ((aux_sym_78 i).2 j : ℕ) : ℕ) = R
  congr 2
  push_cast; field_simp; ring

theorem aux_lem_4707 : aux_sym_6091.aux_sym_7072 := by
  intro g
  obtain ⟨M₀, B, h0, -, h⟩ := AuxNs4386.aux_lem_15914 g
  refine ⟨M₀, Nat.pos_of_ne_zero h0, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨A, hA⟩ := h M hM.ne' hd
  refine ⟨A, B, fun τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  choose n hn using fun i => aux_eq_lem_4515 (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← eq_of_complex_lem_256]
    refine Eq.trans ?_ (aux_lem_5761 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (aux_sym_78.symm c) / ζ ^ n (aux_sym_78.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, AuxNs2092.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, aux_sym_9136 M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := aux_sym_78.surjective c
      have h1 : algebraMap k ℂ (y i) = aux_sym_9136 M τ i / aux_sym_9136 M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := aux_ne_zero_lem_866 (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : aux_sym_10374 g M => y (aux_sym_78.symm c) / ζ ^ n (aux_sym_78.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (aux_sym_78 (g := g) (M := M)).symm y]
    refine AuxNs4304.eq_of_number_field_lem_40 fun v c => ?_
    have aux_sym_6589 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, aux_sym_6589, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

end aux_sym_9078.aux_sym_956
