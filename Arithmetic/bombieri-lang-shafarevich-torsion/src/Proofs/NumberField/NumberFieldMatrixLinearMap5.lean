import Proofs.General.AuxLemmas139
import Proofs.NumberField.NumberFieldMatrixFinrank22
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank7

namespace AuxNs4304

open Matrix NumberField Module AuxNs5712 AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

def matrixComplexComputableDef_2 (b n h : ℕ) : Prop := numberFieldFinrankRingHomDef b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  AuxNs6634 Λ Ω ∧ AuxNs3430 h Ω ∧ AuxNs5872 (matrixComplexDef_84 Ω) j ∧ AuxNs4926 j (-J _ ℤ) h

attribute [local irreducible] Computable in
theorem computable_le_lem_3 : ∃ H : (ℕ × ℕ) × ℕ → ℕ, Computable H ∧ ∀ M C, auxDef_7746 M C → (∀ g, auxDef_8533 g ∣ M g) →
    ∀ b m D n, auxDef_743 (auxDef_5965 b + m) = D → (∀ g ≤ 32 * b, M g ≤ m) → (∀ g ≤ 32 * b, ∀ d ≤ D, C g d ≤ n) →
      (∀ g ≤ 32 * b, M g ^ g * M g ^ g * (M g ^ g * M g ^ g) ≤ n) → matrixComplexComputableDef_2 b n (H ((n, b), D)) := by
  obtain ⟨S, hS, s⟩ := aux_decl_143
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map computable_lem_819 (AuxNs1944.aux_sym_7783.aux_decl_250 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : (ℕ × ℕ) × ℕ → ℕ, Computable Y ∧ ∀ n b D, Y ((n, b), D) =
      auxDef_5311 D * (auxDef_12525 b n * (auxDef_12525 b n).factorial + auxDef_12525 b n + 1) := by
    have aux_sym_1771 := computable_lem_507
    have cp : Computable auxDef_5965 := by
      unfold auxDef_5965
      fun_prop
    obtain ⟨P, aux_sym_6792, p⟩ : ∃ P : ℕ × ℕ → ℕ, Computable P ∧ ∀ n b, auxDef_12525 b n = P (n, b) := by
      unfold auxDef_12525
      generalize auxDef_5311 = τ, auxDef_5965 = d at aux_sym_1771 cp ⊢
      exact ⟨fun x => d x.2 + x.1 + 3 ^ (τ (d x.2) * (x.1 * x.1.factorial + x.1 + 1)), by fun_prop, fun _ _ => rfl⟩
    simp only [p]
    generalize auxDef_5311 = τ at aux_sym_1771 ⊢
    exact ⟨fun x => τ x.2 * (P x.1 * (P x.1).factorial + P x.1 + 1), by fun_prop, fun _ _ _ => rfl⟩
  refine ⟨fun x => S ((W (3 ^ (x.1.1 * (1 + Y x) + x.2)) + 1) ^ x.1.1 + 16 * x.1.2) + 3 ^ (x.1.1 * (1 + Y x) + x.2),
    by fun_prop, fun M C h level b m D n hD hm hc he K _ A σ U t u hb hA hK good x => ?_⟩
  specialize y n b D
  dsimp only
  generalize Y ((n, b), D) = Y at y ⊢
  have g₁ : 8 * SchemeGaloisNs.dim A ≤ 32 * b := by omega
  have g₄ : 8 * SchemeGaloisNs.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := number_field_matrix_ne_zero_lem_6 b n K A σ U t u hb hA hK good x
  obtain ⟨j, aux_sym_5201, pr⟩ := exists_of_matrix_complex_lem_16 factor.1
  refine ⟨Ω, j, factor, ?_, aux_sym_5201, ?_⟩
  · obtain ⟨M₀, h_step_21241, θ⟩ := h (8 * SchemeGaloisNs.dim A)
    obtain ⟨L, _, z, rfl, deg, aux_sym_8326⟩ := own _ (auxDef_5965 b + m) M₀ h_step_21241
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg aux_sym_8326
    have le : n ≤ auxDef_12525 b n := le_add_right le_add_self
    exact (z.of_number_field_finrank_lem_5 M₀ h_step_21241 (le_add_left deg) (θ.aux_lem_1237 z (hc _ g₁ _ deg)
      (aux_sym_8326.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_step_21241, θ⟩ := h (8 * SchemeGaloisNs.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (number_field_matrix_iff_lem (b := auxDef_5965 b + m) M₀ h_step_21241 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (aux_sym_5201.aux_decl_196.of_number_field_finrank_lem_2
    (H := 3 ^ (n * (1 + Y) + D)) M₀ h_step_21241 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, aux_sym_5846⟩ => ?_)).mono le_self_add
  · rw [listSumDef_2, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, aux_sym_8326⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [aux_sym_5846, ← complex_iff_of_matrix_lem_3, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg aux_sym_8326
  rw [← y] at aux_sym_8326
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    aux_le_lem_8027 (θ.aux_lem_1237 z (hc _ g₄ _ deg) aux_sym_8326)⟩

theorem aux_lem_28258 : ∃ β : ℕ → ℕ, (∀ n, β n ≤ n) ∧ AuxNs3176 β ∧ ∀ M C, auxDef_7746 M C →
    (∀ g, auxDef_8533 g ∣ M g) → ∀ b n, b ≤ n → sumDef_214 M C b ≤ n → b ≤ β n := by
  classical
  obtain ⟨H, hH, h⟩ := computable_le_lem_3
  obtain ⟨G, hG, le⟩ := computable_le_lem (f := fun x => ((List.range (x.1 + 1)).map fun D => H (x, D)).sum)
    (aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_7783.map (aux_sym_7783.aux_lem_230 (aux_sym_7783.add .fst (.const 1))) (h := fun x D => H (x, D)) hH)) .id
  refine ⟨fun n => Nat.findGreatest (matrixComplexComputableDef_2 · n (G n)) n, fun n => Nat.findGreatest_le n, ⟨G, hG, fun n =>
    Nat.findGreatest_spec (P := (matrixComplexComputableDef_2 · n (G n))) n.zero_le fun K _ _ _ _ _ _ o => absurd o finrank_pos.not_ge⟩,
    fun M C θ level b n l p => Nat.le_findGreatest l fun K _ A σ U t u hb hA hK good x => ?_⟩
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have q := fun g (o : g ≤ 32 * b) => ((s o).trans le_add_self).trans p
  obtain ⟨Ω, j, a₁, a₂, a₃, a₄⟩ := h M C θ level b _ _ n rfl (fun _ => s)
    (fun g o d o' => ((s o').trans le_add_self).trans (q g o)) (fun g o => le_self_add.trans (q g o))
      K A σ U t u hb hA hK good x
  have := (list_sum_le_lem_4 (fun D => H ((n, b), D)) (le_self_add.trans p)).trans (le n b l)
  exact ⟨Ω, j, a₁, a₂.mono this, a₃, a₄.mono this⟩

theorem aux_lem_6588 : numberFieldFinrankComputableDef_4 := by
  intro _ field
  obtain ⟨β, hβ, s, aux_sym_9646⟩ := aux_lem_28258
  obtain ⟨H, hH, complete⟩ := s.aux_lem_11746 hβ
  obtain ⟨R, hR, search⟩ := aux_lem_5554 field
  have n : Computable fun x : (ℕ × ℕ) × SchemeGaloisNs.aux_sym_4014 × ℕ => x.2.2 := aux_sym_7783.snd .snd
  have := hH.comp (n.pair (aux_sym_7783.add (aux_sym_7783.add n (aux_sym_7783.aux_decl_90 .fst)) (aux_sym_7783.snd .fst)))
  refine ⟨_, AuxNs255.computable_of_list_lem_22 (aux_sym_7783.aux_lem_230 (aux_sym_7783.add (aux_sym_7783.aux_decl_90 .fst) (.const 1)))
    (hR.comp ((aux_sym_7783.snd .fst).pair (Computable.snd.pair (this.comp .fst)))), fun b E α n _ h₂ =>
      ⟨fun x hx => ?_, fun e C aux_sym_3533 p deg aux_sym_8326 A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, aux_sym_7209⟩ := (search α n g _).1 x hx
    obtain ⟨A, good, h_step_31642⟩ := aux_lem_27894 aux_lem_24394 g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, aux_sym_7209 A h_step_31642⟩
  · have l := aux_sym_9646 _ _ (aux_lem_26885 aux_sym_3533) (aux_lem_14773 e) b (n + b + E) (by omega)
      (le_add_left p)
    obtain ⟨k, m, c, valid, small, h_step_31642⟩ := complete _ n (n + b + E) A h₂ (by omega)
      (deg.trans (min_le_min_right _ l)) aux_sym_8326 ⟨good.1.trans l, good.2⟩
    obtain ⟨x, hx, aux_sym_7209⟩ := (search α n _ _).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, aux_sym_7209 A h_step_31642⟩

end AuxNs4304
