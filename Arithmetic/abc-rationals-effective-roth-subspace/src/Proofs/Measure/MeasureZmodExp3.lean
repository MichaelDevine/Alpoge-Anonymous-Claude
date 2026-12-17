import Proofs.Finset.NnrealFinsetCardLe16
import Proofs.Finset.ExpNnrealFinsetEq2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem zmod_lem_62 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k

theorem aux_lem_27305 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (R : aux_sym_4113 K dep τ) (q : Nat.Primes) (m : ℕ) (g : aux_sym_4202)
    (hoff : auxDef_8549 (auxDef_14037 g R.Z) (aux_sym_10771 (aux_sym_1233 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π
        / 4)) :
    AuxNs114.zmodFinsetDef_7 K.level R.I R.aux_sym_288 g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : AuxStruct196 dep → auxDef_3536 :=
      fun β ω => aux_sym_10771 (aux_sym_1233 K dep τ u) R.Z (auxDef_11022 K dep τ β) ω
  have hπ : 0 < K.π := h.aux_sym_10912.1
  obtain ⟨B, hB, aux_sym_3246⟩ := (AuxNs3387.of_card_lem_104 h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (aux_lem_13364 R.Z (auxDef_10393 K dep) 0 R.aux_sym_662 Function.Embedding.inr)
    (fun α => (aux_le_lem_213 h (.inr α)).2) (card_le_lem_233 h hs).2.2).1
  have h_step_6815 : auxDef_8549 L (auxDef_14037 g R.aux_sym_288) (K.π / 4) :=
    aux_lem_31508 _ _ _ (aux_lem_16210 _ _ _ hoff fun β v => v (auxDef_11022 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP h_step_55255 => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h_step_8840 : P ≠ q := fun e => h_step_55255 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, h_step_35869⟩ := aux_sym_3246 P hP fun h => h_step_55255 (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (AuxNs114.aux_lem_27620 aux_lem_26229 aux_lem_15950
      AuxNs6801.aux_lem_16667).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.fld_2982 α) R.aux_sym_9193 h_step_35869
  let U := (zmod_lem_62 h_step_8840 n).unit ^ m
  let f : aux_sym_788 dep → (auxDef_7075 K dep → ℤ) → ℤ := fun β => (aux_exists_lem_499 hs u β).choose
  let Y : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → auxDef_7075 K dep → ℤ :=
    fun c x => R.Z (.inl x) (aux_sym_383 R.I c)
  let w : AuxStruct196 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α =>
    if α.2 then 1 else U ^ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 α.1)
  let s : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → AuxStruct196 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I →
      (AuxStruct196 dep → ZMod ((P : ℕ) ^ n)) ≃ (AuxStruct196 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := aux_sym_1256.Indep.aux_sym_4519 hE.1 hind e
  let E₁ : AuxStruct196 dep → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun α ω =>
    e (aux_sym_1256.aux_sym_9859 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (aux_sym_1256.aux_sym_9859 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => aux_sym_1256.aux_sym_1069.eq_of_finset_lem_437 (R.fld_878 x) ω
      change s (aux_sym_1256.aux_sym_9859 R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, aux_sym_10771, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (aux_exists_lem_499 hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (aux_sym_1256.aux_sym_9859 R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, aux_sym_10771, auxDef_11022, aux_sym_1233]
  have h_step_20940 : AuxNs2068 ((P : ℕ) ^ n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_step_29921 := aux_lem_27181 _ (auxDef_14037 g R.aux_sym_288) E₁ _ (aux_lem_28465 _ _ _ E₁ K.π (K.π /
      4) h_step_20940 h_step_6815)
    (fun β => (R.aux_sym_662.1 (auxDef_11022 K dep τ β)).aux_decl_574 g) g⁻¹
  have h_step_14939 : auxDef_14037 g⁻¹ (auxDef_14037 g R.aux_sym_288) = R.aux_sym_288 := by
    funext β
    change aux_decl_574 (g⁻¹ * g) (R.aux_sym_288 β) = R.aux_sym_288 β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_14939] at h_step_29921
  refine ⟨fun α => aux_decl_574 g⁻¹ (E₁ α), aux_lem_21966 _ _ _ _ _ h_step_29921 (by linarith), ?_⟩
  have hfix : (fun ω α => aux_decl_574 g⁻¹⁻¹ (aux_decl_574 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change aux_decl_574 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]

namespace AuxNs2605
variable {R : aux_sym_4113 K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem log_le_lem_410 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (hg : AuxNs2605 R q m) (l : ι) :
    τ l * K.J ≤ (m * auxDef_2913 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * auxDef_2913 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := aux_le_lem_6698 hs l
  have h_step_31128 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr' : (auxDef_2913 K τ l : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ := h.aux_le_lem_5181 (i := 0) (j := 13) (by norm_num)
  have aux_sym_5952 : (K.Q : ℝ) ^ 13 * K.auxDef_12364 = K.J := h.aux_eq_lem_8302
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    h.aux_eq_lem_14878 K.J (by norm_num)
  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.auxDef_12364 :=
    h.aux_le_lem_4366 h.aux_lt_lem_956.le (by norm_num)
  have hX := h.aux_sym_2227.1
  have hL := h.aux_lt_lem_59
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.aux_lt_lem_170 13).le h_step_31128]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.auxDef_12364)) hx0 (by positivity)]

private theorem exp_le_lem_96 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (hg : AuxNs2605 R q m) {z : ι → ℤ}
    (hz : expDef_83 K q (fun l => m * auxDef_2913 K τ l) z) (β : aux_sym_788 dep) :
    |(z (G.aux_sym_788.aux_sym_73 β) : ℝ)| * Real.exp (auxDef_10393 K dep (.inr (β, true)) + K.aux_sym_6269) ≤
      Real.exp (auxDef_10393 K dep (auxDef_11022 K dep τ (β, false))) := by
  set r := auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)
  have hW : auxDef_10393 K dep (auxDef_11022 K dep τ (β, false)) = K.fld_228 + r * K.auxDef_12364 :=
    aux_eq_lem_3610 β (aux_le_lem_6698 hs _).2.1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (aux_le_lem_6698 hs _).1
  have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
  have aux_sym_5406 : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.auxDef_12364) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.aux_sym_2227.1))
      (by positivity : (0 : ℝ) ≤ r)
    linarith
  rw [hW, show auxDef_10393 K dep (.inr (β, true)) = K.aux_sym_6269 from rfl]
  calc |(z (G.aux_sym_788.aux_sym_73 β) : ℝ)| * Real.exp (K.aux_sym_6269 + K.aux_sym_6269)
      ≤ Real.exp (r * K.auxDef_12364) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
          Real.exp (K.aux_sym_6269 + K.aux_sym_6269) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.fld_228 + r * K.auxDef_12364) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.aux_sym_2227.2.2.2.1]

theorem aux_lem_10226 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (hg : AuxNs2605 R q m) :
    (∀ l, τ l * K.J ≤ (m * auxDef_2913 K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * auxDef_2913 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → aux_sym_4202, mv 0 = 1 ∧
        ∀ z, expDef_83 K q (fun l => m * auxDef_2913 K τ l) z →
          auxDef_8549 (auxDef_14037 (mv z) R.Z) (aux_sym_10771 (auxDef_7645 K dep τ z) R.Z) K.π ∧
            auxDef_8549 (auxDef_14037 (mv z) R.aux_sym_288) (G.aux_sym_53 dep z R.aux_sym_288) K.π := by
  refine ⟨hg.log_le_lem_410 h hs, ?_⟩
  have hsep : auxDef_2870 (fun β : aux_sym_788 dep => auxDef_11022 K dep τ (β, false))
      fun β => (.inr (β, true) : auxDef_689 K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (aux_injective_lem_316 hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (aux_injective_lem_316 hs e)).2⟩
  have hex : ∀ z, ∃ g : aux_sym_4202, expDef_83 K q (fun l => m * auxDef_2913 K τ l) z →
      auxDef_8549 (auxDef_14037 g R.Z) (aux_sym_10771 (auxDef_7645 K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : expDef_83 K q (fun l => m * auxDef_2913 K τ l) z
    · obtain ⟨g, hg'⟩ := h.exists_of_exp_card_lem (fun β => z (G.aux_sym_788.aux_sym_73 β)) hsep hs.card_fld_6
        R.aux_sym_662 (hg.exp_le_lem_96 h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.aux_sym_10912.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : auxDef_8549 (auxDef_14037 (if z = 0 then 1 else (hex z).choose) R.Z)
      (aux_sym_10771 (auxDef_7645 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : aux_sym_10771 (auxDef_7645 K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [aux_sym_10771, auxDef_7645, aux_sym_6676]
      rw [e, show auxDef_14037 1 R.Z = R.Z from rfl]
      simp [auxDef_8549, aux_sym_1256.aux_sym_297, h.aux_sym_10912.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.aux_sym_53 dep z R.aux_sym_288 =
      fun α ω => aux_sym_10771 (auxDef_7645 K dep τ z) R.Z (auxDef_11022 K dep τ α) ω := by
    funext α ω
    have e := congrFun (aux_eq_lem_1911 hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.aux_sym_53, aux_sym_4113.aux_sym_288, aux_sym_10771] using e.symm
  rw [e]
  exact aux_lem_16210 _ _ _ key fun α v => v (auxDef_11022 K dep τ α)

end AuxNs2605

end aux_sym_4781.AuxStruct286
