module
public import Proofs.Measure.MeasureZmodPrime168
public import Proofs.Measure.MeasureIntegralZmodLe7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (aux_sym_9860 : aux_sym_10109 D)

namespace MeasureZmodNs2

variable {n : ℕ} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)}

theorem eq_of_zmod_lem_29 {x y : ZMod (p ^ (n + 1))}
    (h1 : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n))) (h2 : zmodDef_29 p n x = zmodDef_29 p n y) :
    x = y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  unfold zmodDef_29 at h2
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have hlt : ∀ z : ZMod (p ^ (n + 1)), z.val / p ^ n < p := fun z => by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp n), mul_comm, ← pow_succ]
    exact ZMod.val_lt z
  rw [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h2
  apply ZMod.val_injective
  rw [← Nat.mod_add_div x.val (p ^ n), ← Nat.mod_add_div y.val (p ^ n), h1, h2]

def zmodPrimeCardDef_3 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), zmodDef_29 p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => eq_of_zmod_lem_29 (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

omit [W.IsDense] in
theorem lt_of_nnreal_lem_8 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 (n + 1) a) :
    AuxNs5949 n (fun i μ => if i < n then a i μ - 1 else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact (ha.1 m).sub measurable_const
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact le_trans tsub_le_self (hB m μ)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact tsub_le_tsub_right (ha.2.2.1 m μ) 1
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem lt_of_nnreal_lem_16 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 (n + 1) a) :
    AuxNs5949 n (fun i μ => if i < n then a i μ else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact ha.1 m
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact hB m μ
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact ha.2.2.1 m μ
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem aux_lem_26180 (j : ℕ) : AuxNs5949 j (auxDef_5939 j 1) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [auxDef_5939]
    split_ifs
    · exact measurable_const
    · exact measurable_const
  · simp only [auxDef_5939]
    split_ifs <;> simp
  · simp only [auxDef_5939]
    split_ifs with h1 h2 <;> simp
    omega
  · simp only [auxDef_5939]
    simp only [show ¬ m < j by omega, ↓reduceIte]

omit [W.IsDense] in
theorem of_zmod_lem_228 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (hU : AuxNs2909 fun o => ((h_step_36706 o, h_step_26997 o), Z o))
    (c : ZMod (p ^ n)) : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o => h_step_36706 o + c * h_step_26997 o) h_step_26997) Z) := by
  let e : (ZMod (p ^ n) × ZMod (p ^ n)) × Γ ≃ (ZMod (p ^ n) × ZMod (p ^ n)) × Γ :=
    { toFun := fun q => ((q.1.1 + c * q.1.2, q.1.2), q.2)
      invFun := fun q => ((q.1.1 - c * q.1.2, q.1.2), q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact aux_sym_1069.aux_lem_17925 hU e

theorem lt_of_zmod_nnreal_lem (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c)
    (aux_sym_4153 : ∀ i ≤ n, ∀ μ ∈ aux_decl_165 p, 1 ≤ a i μ) (han : ∀ μ ∈ aux_decl_165 p, a n μ ≤ 1)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] {F₁ F₂ : aux_sym_1797 → ZMod (p ^ (n + 1))} {Q : aux_sym_1797 → ρ}
    {aux_sym_658 h_step_9313 : aux_sym_1797 → ZMod (p ^ n)} (hF₁ : AuxNs2909 F₁) (hF₂ : AuxNs2909 F₂)
    (hr₁ : ∀ o, (((F₁ o).val : ℕ) : ZMod (p ^ n)) = aux_sym_658 o) (hr₂ : ∀ o, (((F₂ o).val : ℕ) : ZMod (p ^ n)) = h_step_9313 o)
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 aux_sym_658 h_step_9313) fun o => (zmodDef_29 p n (F₁ o), Q o))) :
    (zmodPrimeNnrealDef_6 aux_sym_9860 n (fun i μ => if i < n then a i μ else 0) aux_sym_658 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n c h_step_9313) ⊞₂
        aux_sym_9505 W (fun o => (zmodDef_29 p n (F₁ o), Q o)) =
      (zmodPrimeNnrealDef_6 aux_sym_9860 (n + 1) a F₁ ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 (n + 1) c F₂) ⊞₂ aux_sym_9505 W Q := by
  set top : aux_sym_1797 → ZMod p := fun o => zmodDef_29 p n (F₁ o) with htop
  obtain ⟨hLE, h_step_18853, h_step_23585⟩ := aux_sym_3104.1 hU
  obtain ⟨h_step_8996, h_step_49914, h_step_49653⟩ := aux_sym_3104.1 hLE
  obtain ⟨h_step_73, h_step_37183, h_step_4604⟩ := aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 top Q) from h_step_18853)
  have fL : auxDef_10189 aux_sym_658 (aux_sym_352 aux_sym_658 h_step_9313) := fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    exact h.1
  have h_step_11979 : auxDef_10189 h_step_9313 (aux_sym_352 aux_sym_658 h_step_9313) := fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    exact h.2
  have aux_sym_3610 : auxDef_10189 top (aux_sym_352 top Q) := fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    exact h.1
  have aux_sym_3294 : auxDef_10189 Q (aux_sym_352 top Q) := fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    exact h.2
  have h_step_29347 : Indep (aux_sym_352 aux_sym_658 h_step_9313) (aux_sym_352 top Q) := h_step_23585
  have h_step_23698 : Indep aux_sym_658 top := h_step_29347.mono fL aux_sym_3610
  have h_step_13802 : Indep top (aux_sym_352 aux_sym_658 h_step_9313) := h_step_29347.symm.mono aux_sym_3610 (aux_sym_1069.aux_lem_22342 _)
  set b : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then a i μ - 1 else 0 with h_step_48490
  have hb : AuxNs5949 n b := lt_of_nnreal_lem_8 ha
  have hb1 : AuxNs5949 (n + 1) b := ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (by omega)⟩
  have hA : zmodPrimeNnrealDef_6 aux_sym_9860 (n + 1) a F₁ = zmodPrimeNnrealDef_6 aux_sym_9860 n b aux_sym_658 ⊞₂ aux_sym_9505 W F₁ := by
    rw [aux_eq_lem_9027 aux_sym_9860 (b := b + auxDef_5939 (n + 1) 1) (fun i μ hμ => ?_), aux_eq_lem_14879 aux_sym_9860 hb1 (aux_lem_26180 _) hF₁,
      aux_lem_7330 aux_sym_9860 hW le_rfl hF₁, (aux_eq_lem_12799 aux_sym_9860 hb (Nat.le_succ n) hF₁).2]
    · have e1 : aux_sym_27 p n ∘ F₁ = aux_sym_658 := funext fun o => hr₁ o
      have e2 : aux_sym_27 p (n + 1) ∘ F₁ = F₁ := funext fun o => eq_of_zmod_lem_193 _
      rw [e1, e2]
    · simp only [Pi.add_apply, h_step_48490, auxDef_5939]
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (aux_sym_4153 i hi.le μ hμ)).symm
      · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Pi.one_apply, zero_add]
        exact le_antisymm (han μ hμ) (aux_sym_4153 _ le_rfl μ hμ)
      · simp only [show ¬ i < n by omega, show ¬ i < n + 1 by omega, ↓reduceIte, ha.2.2.2 i (by omega)]
        simp
  have hX : zmodPrimeNnrealDef_6 aux_sym_9860 n (fun i μ => if i < n then a i μ else 0) aux_sym_658 = zmodPrimeNnrealDef_6 aux_sym_9860 n b aux_sym_658 ⊞₂ aux_sym_9505 W aux_sym_658 := by
    rw [aux_eq_lem_9027 aux_sym_9860 (b := b + auxDef_5939 n 1) (fun i μ hμ => ?_), aux_eq_lem_14879 aux_sym_9860 hb (aux_lem_26180 _) h_step_8996,
      aux_lem_7330 aux_sym_9860 hW le_rfl h_step_8996]
    · have e2 : aux_sym_27 p n ∘ aux_sym_658 = aux_sym_658 := funext fun o => eq_of_zmod_lem_193 _
      rw [e2]
    · simp only [Pi.add_apply, h_step_48490, auxDef_5939]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (aux_sym_4153 i hi.le μ hμ)).symm
      · simp only [hi, ↓reduceIte, Pi.zero_apply, add_zero]
  have hC : zmodPrimeNnrealDef_6 aux_sym_9860 (n + 1) c F₂ = zmodPrimeNnrealDef_6 aux_sym_9860 n c h_step_9313 := by
    rw [(aux_eq_lem_12799 aux_sym_9860 hc (Nat.le_succ n) hF₂).2]
    congr 1
    exact funext fun o => hr₂ o
  have hFE : aux_sym_9505 W F₁ = aux_sym_9505 W aux_sym_658 ⊞₂ aux_sym_9505 W top := by
    rw [← (aux_sym_9780 h_step_23698).1]
    apply aux_eq_lem_12077
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq] at h
      exact eq_of_zmod_lem_29 (by rw [hr₁, hr₁, h.1]) h.2
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq, htop]
      exact ⟨by rw [← hr₁ ω, ← hr₁ ω', h], by rw [h]⟩
  have aux_sym_5944 : aux_sym_9505 W (fun o => (zmodDef_29 p n (F₁ o), Q o)) = aux_sym_9505 W top ⊞₂ aux_sym_9505 W Q := (aux_sym_9780 h_step_4604).1
  have h_step_40196 := (aux_sym_9860.aux_lem_5543 h_step_8996).2 _ (aux_sym_6999 aux_sym_9860 hb (E := aux_sym_658))
  have h_step_4238 := (aux_sym_9860.aux_lem_5543 h_step_8996).2 _ (aux_sym_6999 aux_sym_9860 (lt_of_nnreal_lem_16 ha) (E := aux_sym_658))
  have aux_sym_10901 := (aux_sym_9860.aux_lem_5543 h_step_49914).2 _ (aux_sym_6999 aux_sym_9860 hc (E := h_step_9313))
  set X := zmodPrimeNnrealDef_6 aux_sym_9860 n (fun i μ => if i < n then a i μ else 0) aux_sym_658 with h_step_47152
  set B := zmodPrimeNnrealDef_6 aux_sym_9860 n b aux_sym_658 with h_step_18648
  set C := zmodPrimeNnrealDef_6 aux_sym_9860 n c h_step_9313 with h_step_29206
  have s1 : B ⊞₂ (aux_sym_9505 W aux_sym_658 ⊞₂ aux_sym_9505 W top) = aux_sym_9505 W top ⊞₂ X := by
    calc B ⊞₂ (aux_sym_9505 W aux_sym_658 ⊞₂ aux_sym_9505 W top) = (aux_sym_9505 W top ⊞₂ aux_sym_9505 W aux_sym_658) ⊞₂ B := by
          rw [aux_sym_7494 (aux_sym_9505 W aux_sym_658) (aux_sym_9505 W top), aux_sym_7494 B]
      _ = aux_sym_9505 W top ⊞₂ (aux_sym_9505 W aux_sym_658 ⊞₂ B) :=
          (dist_eq_lem_62 h_step_23698.symm (aux_lem_13361 h_step_73.1) (aux_sym_9660 h_step_73.1) (aux_sym_9660 h_step_8996.1) h_step_40196.2).2.symm
      _ = aux_sym_9505 W top ⊞₂ X := by rw [aux_sym_7494 (aux_sym_9505 W aux_sym_658) B, hX]
  have s2 : (aux_sym_9505 W top ⊞₂ X) ⊞₂ C = aux_sym_9505 W top ⊞₂ (X ⊞₂ C) :=
    (dist_eq_lem_62 h_step_13802 (aux_lem_13361 h_step_73.1) (aux_sym_9660 h_step_73.1) (h_step_4238.2.mono fL) (aux_sym_10901.2.mono h_step_11979)).2.symm
  have h_step_11863 : AuxNs3846 (X ⊞₂ C) := (aux_eq_lem_716 h_step_49653 h_step_4238.1 h_step_4238.2 aux_sym_10901.2).2 aux_sym_10901.1
  have h_step_17879 : aux_sym_34 (aux_sym_352 aux_sym_658 h_step_9313) (X ⊞₂ C) := fun g hg => by
    rw [aux_sym_5795, h_step_4238.2.mono fL g hg, aux_sym_10901.2.mono h_step_11979 g hg]
  have aux_sym_7098 : (X ⊞₂ C) ⊞₂ (aux_sym_9505 W top ⊞₂ aux_sym_9505 W Q) = ((X ⊞₂ C) ⊞₂ aux_sym_9505 W top) ⊞₂ aux_sym_9505 W Q :=
    (dist_eq_lem_62 h_step_29347 h_step_11863 h_step_17879 ((aux_sym_9660 h_step_73.1).mono aux_sym_3610) ((aux_sym_9660 h_step_37183.1).mono aux_sym_3294)).2
  rw [hC, hA, hFE, aux_sym_5944, aux_sym_7098, aux_sym_7494 (X ⊞₂ C) (aux_sym_9505 W top), ← s2, ← s1]


end MeasureZmodNs2

end aux_sym_9833
