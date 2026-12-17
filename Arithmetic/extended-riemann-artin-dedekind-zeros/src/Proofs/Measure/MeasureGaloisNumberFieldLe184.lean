module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldLe211
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureGaloisNumberField192
public import Proofs.Measure.MeasureGaloisNumberFieldExists9
public import Proofs.Measure.MeasureGaloisNumberField206

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem dist_le_lem_268 {m q q' q'' : ℕ} [NeZero q] [NeZero q'] [NeZero q''] {a a' : aux_sym_4209 L}
    (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a') (hle : ∀ τ k μ, a τ k μ ≤ a' τ k μ)
    (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m q') (hq'' : aux_sym_7570 w sc m q'') {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {Y : aux_sym_1797 → aux_sym_8728 w.D q'} {X' : aux_sym_1797 → aux_sym_8728 w.D q''} (hXY : AuxNs2909 (aux_sym_352 X Y)) (hX' : AuxNs2909 X') (s : 𝓞 L)
    (hs : s = 1 ∨ s = -1) (h : aux_sym_297 (fun o => w.algHomDef_175 1 X' o ≠ w.algHomDef_175 1 X o + s * w.algHomDef_175 1 Y o) ≤ sc.τ / 8) :
    dist (R.aux_sym_3555 a q'' X' ⊞₂ R.aux_sym_3555 a' q' Y) (R.aux_sym_3555 a q X ⊞₂ R.aux_sym_3555 a' q' Y) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hm1, hmn, g, h_step_4520, h_step_47962, hon⟩ := ha
  have ha₀ : AuxNs5212 w sc c B m a := ⟨hm1, hmn, g, h_step_4520, h_step_47962, hon⟩
  obtain ⟨-, -, g', -, -, h_step_24504⟩ := id ha'
  obtain ⟨hX, hY, -⟩ := aux_sym_3104.1 hXY
  have h_step_446 : (AuxStruct286.depth sc m).n = m := AuxStruct286.aux_eq_lem_8452 hm1 hmn
  have hx := AuxNs6500.alg_hom_lem_217 R ha₀ ha' hq'' hq' hX' hY
  have hx' := AuxNs6500.alg_hom_lem_217 R ha₀ ha' hq hq' hX hY
  obtain ⟨⟨⟨-, h_step_37521⟩, -, -, h_step_49283, h_step_38957, -⟩, -, h_step_12496, aux_sym_10160⟩ := h_step_4520
  have aux_sym_7472 : w.AuxStruct101 sc.ω := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs1736.aux_sym_1790 w h_step_12496
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_40507 : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans h_step_40507
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := (le_self_pow₀ h_step_18879 (by norm_num : (10 : ℕ) ≠ 0)).trans aux_sym_10160
  have h32 : 32 * w.aux_sym_9065 ≤ sc.T := by
    rcases le_or_gt w.aux_sym_9065 2 with h2 | h2
    · linarith
    · have h_step_256 : (2 : ℝ) ^ 9 ≤ w.aux_sym_9065 ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have h_step_42554 : w.aux_sym_9065 ^ 10 = w.aux_sym_9065 * w.aux_sym_9065 ^ 9 := by ring
      nlinarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ aux_sym_9572 hc0).trans h_step_49283
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_17974 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_step_17974 hc0).trans h_step_38957
  have h_step_11548 : 1 ≤ sc.lo := h_step_17974.trans hlo
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_34208 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_step_37521 h_step_45916.le
    rwa [inv_mul_cancel₀ h_step_45916.ne'] at this
  have h_step_33208 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.aux_sym_9065) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have aux_sym_7858 : w.aux_sym_9065 ≤ sc.τ * g.β * w.aux_sym_9065 := le_mul_of_one_le_left (by linarith) h_step_34208
    linarith
  have h_step_46249 : Loc (fun _ : aux_sym_1797 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_step_8519 : H (fun _ : aux_sym_1797 => ()) ≤ (AuxStruct286.depth sc m).T ^ 2 := by
    have : H (fun _ : aux_sym_1797 => ()) = 0 := by simp [H, aux_sym_297]
    rw [this]
    positivity
  have key := dist_le_of_alg_hom_zmod_lem (sd := AuxStruct286.depth sc m) h_step_45000 aux_sym_7472 hx hx' h_step_46249 h_step_46249 h_step_8519 h_step_8519
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274] at key
    calc _ ≤ 0 + (AuxStruct286.depth sc m).e * (AuxStruct286.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have h_step_33655 : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans h_step_43370
  have h_step_1237 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 m
  have h_step_48348 : 0 ≤ sc.Y ^ m := pow_nonneg h_step_33655 m
  have hQ : sc.Y ^ m * sc.lo ≤ min (q : ℝ) (q' : ℝ) := le_min hq.1 hq'.1
  have h_step_18664 : (0 : ℝ) < ((min q q' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_min (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q')))
  have hPQ : (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ min q q' := by
    rw [h_step_446]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ ((min q q' : ℕ) : ℝ) := by
      push_cast
      calc ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := h_step_1237
        _ ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_step_48348 h_step_11548
        _ ≤ _ := hQ
    exact_mod_cast this
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / ((min q q' : ℕ) : ℝ) ≤
      sc.τ / 32 := by
    rw [div_le_iff₀ h_step_18664, h_step_446]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left h_step_1237 (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right h_step_33208 h_step_48348
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * min (q : ℝ) (q' : ℝ) := mul_le_mul_of_nonneg_left hQ (by positivity)
  obtain ⟨E', h_step_42058⟩ := MeasureGaloisNs68.alg_hom_zmod_exists_lem_7 w hSp (AuxStruct286.depth sc m).n (min q q') hPQ
    (min_le_left _ _) (min_le_right _ _) hXY
  have hE := MeasureGaloisNs68.of_alg_hom_zmod_lem_9 w hSp h_step_42058 s hs h
  have hA : ∀ i : Fin 2 × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth sc m).n (![a, a'] i.1 i.2) := by
    rintro ⟨i, τ⟩
    rw [h_step_446]
    fin_cases i
    · simpa using (hon τ).1
    · simpa using (h_step_24504 τ).1
  have hle' : ∀ τ k μ, ![a, a'] (0 : Fin 2) τ k μ ≤ ![a, a'] (1 : Fin 2) τ k μ := by
    intro τ k μ
    simpa using hle τ k μ
  refine ⟨MeasureGaloisNs9.algHomZmodDef_4 (w.aux_sym_3555 P (AuxStruct286.depth sc m).n s) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨h_step_42058.1, fun α τ => (h_step_42058.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := MeasureGaloisNs9.finset_of_alg_hom_zmod_lem_3 w hSp hA hle' h_step_42058 (w.aux_sym_3555 P (AuxStruct286.depth sc m).n s)
  simp only [hcone, dist_self, le_refl]

theorem dist_finset_le_of_card_lem_2 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → aux_sym_4209 L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, AuxNs5212 w sc c B m (a i)) (ha' : ∀ i, AuxNs5212 w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, aux_sym_7570 w sc m (q i)) (hq' : ∀ i, aux_sym_7570 w sc m (q' i))
    (hq'' : ∀ i, aux_sym_7570 w sc m (q'' i)) {X : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)} {Y : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q' i)}
    {X' : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q'' i)} (hXY : AuxNs2909 (aux_sym_352 (fun o i => X i o) (fun o i => Y i o)))
    (h_step_31549 : AuxNs2909 (aux_sym_352 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, aux_sym_297 (fun o => w.algHomDef_175 1 (X' i) o ≠ w.algHomDef_175 1 (X i) o + s i * w.algHomDef_175 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q'' i) (X' i)) ⊞₂ aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a' i) (q' i) (Y i))
      ((aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q i) (X i)) ⊞₂ aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  exact MeasureGaloisNs172.dist_finset_le_of_card_lem_2 R hν hc ha ha' hle hq hq' hq'' hXY h_step_31549 s hs h

end aux_sym_10207.AuxNs205
