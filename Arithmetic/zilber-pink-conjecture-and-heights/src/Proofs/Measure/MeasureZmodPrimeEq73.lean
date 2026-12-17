module
public import Proofs.Metric.ZmodPrimeDistLe25
public import Proofs.Measure.MeasureZmodPrime170
public import Proofs.Measure.MeasureDistNnreal22
public import Proofs.Measure.MeasureZmodPrimeLe84
public import Proofs.Measure.MeasurePrimeNnreal9
public import Proofs.Measure.MeasureZmodPrime173
public import Proofs.Measure.MeasureMatrixDet37

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1439
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_9833

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_zmod_lem_29 {n : ℕ} {x y : ZMod (p ^ (n + 1))}
    (hr : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n)))
    (ht : (((x).val / p ^ n : ℕ) : ZMod p) = (((y).val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : x.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt x
  have hy : y.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt y
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

theorem zmod_eq_lem_173 {n : ℕ} (x : ZMod (p ^ (n + 1))) :
    ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def zmodDef_291 (q : ℕ) (c : ZMod q) : ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun z := (z.1 + c * z.2, z.2)
  invFun z := (z.1 - c * z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem aux_lem_15142 {q : ℕ} [NeZero q] {F₁ F₂ : aux_sym_1797 → ZMod q} (h : AuxNs2909 (aux_sym_352 F₁ F₂)) (c : ZMod q) :
    AuxNs2909 (aux_sym_352 (fun o => F₁ o + c * F₂ o) F₂) :=
  h.comp (aux_lem_18682 (zmodDef_291 q c))


theorem zmod_lem_133 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    (((x + (p : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) =
      ((x.val : ℕ) : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) := by
  rw [zmod_eq_lem_173, zmod_eq_lem_173 x, zmod_eq_lem_173 y, map_add, map_mul, map_natCast]

theorem aux_lem_16624 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] (e : Γ ≃ Δ × Θ) :
    AuxNs234 fun a => (e a).1 := by
  intro c
  have h₁ : Nat.card {a // (e a).1 = c} = Nat.card {x : Δ × Θ // x.1 = c} :=
    Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have e₂ : {x : Δ × Θ // x.1 = c} ≃ Θ :=
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(c, t), rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, h⟩ := x
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [h₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod, mul_comm]

theorem zmod_lem_39 {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : aux_sym_1797 → ZMod (p ^ (n + 1))} {R R' : aux_sym_1797 → ρ} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)}
    (hu : AuxNs2909 fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = h_step_36706 o + v * h_step_26997 o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = h_step_26997 o) :
    AuxNs2909 fun o => ((h_step_36706 o, h_step_26997 o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let red : ZMod (p ^ (n + 1)) → ZMod (p ^ n) := fun x => ((x.val : ℕ) : ZMod (p ^ n))
  let g : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ →
      ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ) :=
    fun x => (((red x.1 - v * red x.2.1, red x.2.1), ((((x.1).val / p ^ n : ℕ) : ZMod p), x.2.2.1)),
      ((((x.2.1).val / p ^ n : ℕ) : ZMod p), x.2.2.2))
  have hinj : Function.Injective g := by
    rintro ⟨a, b, r, r'⟩ ⟨a', b', s, s'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨⟨hA, hB⟩, aux_sym_7163, hr⟩, aux_sym_8993, hr'⟩ := h
    have hA' : red a = red a' := by rw [hB] at hA; exact sub_left_injective hA
    have ha : a = a' := eq_of_zmod_lem_29 hA' aux_sym_7163
    have hb : b = b' := eq_of_zmod_lem_29 hB aux_sym_8993
    rw [ha, hb, hr, hr']
  have hcard : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ) =
      Fintype.card (((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ)) := by
    simp only [Fintype.card_prod, ZMod.card, pow_succ]
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩)
  have hc := hu.comp (aux_lem_16624 e)
  convert hc using 1
  funext o
  simp only [Function.comp_apply, e, Equiv.ofBijective_apply, g, red, h₁, h₂, add_sub_cancel_right]


theorem of_finset_lem_385 {Γ : Type} {L : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : auxDef_10189 L (aux_sym_9859 I)) : Loc L :=
  ⟨I, fun x y hxy => h x y (funext fun n => hxy n (by exact_mod_cast n.2))⟩

theorem of_dist_finset_lem_3 {W : zmodPrimeDef_17 p} [W.IsDense] {I₀ : Finset aux_sym_247} {η δ : ℝ} {u u' : W.M.F}
    (hu : AuxNs3398 I₀ η u) (h : dist u' u ≤ δ) : AuxNs3398 I₀ (η + δ) u' := by
  have hc := aux_lem_5172 (X := W.M.F) (aux_sym_9859 I₀)
  have hC := hc.1.aux_sym_571 hc.2
  unfold AuxNs3398 at *
  calc dist u' (aux_decl_921 (aux_sym_9859 I₀) u') ≤ dist u' (aux_decl_921 (aux_sym_9859 I₀) u) := dist_le_lem_261 hC _ (aux_sym_5184 hC u)
    _ ≤ dist u' u + dist u (aux_decl_921 (aux_sym_9859 I₀) u) := dist_triangle _ _ _
    _ ≤ δ + η := add_le_add h hu
    _ = η + δ := add_comm _ _

theorem of_dist_finset_lem {W : zmodPrimeDef_17 p} [W.IsDense] {I₀ : Finset aux_sym_247} {Γ Δ : Type} {L : aux_sym_1797 → Γ}
    {Z : aux_sym_1797 → Δ} {δ : ℝ} (hL : auxDef_10189 L (aux_sym_9859 I₀)) (h : dist (aux_sym_9505 W L) (aux_sym_9505 W Z) ≤ δ) : AuxNs3398 I₀ δ (aux_sym_9505 W Z) := by
  have h0 : AuxNs3398 I₀ 0 (aux_sym_9505 W L) := aux_lem_12541 (aux_sym_34.mono (aux_sym_9660 (of_finset_lem_385 hL)) hL)
  simpa using of_dist_finset_lem_3 h0 (by rw [dist_comm]; exact h)


section Cone

variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)

theorem nnreal_lem_6 {n : ℕ} : AuxNs5949 n (Cone.auxDef_5939 n (1 : ℝ → ℝ≥0)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold Cone.auxDef_5939; split_ifs
    · exact measurable_one
    · exact measurable_zero
  · unfold Cone.auxDef_5939; split_ifs <;> simp
  · unfold Cone.auxDef_5939; split_ifs <;> first | omega | simp
  · unfold Cone.auxDef_5939; simp [show ¬ m < n by omega]

open AuxNs1532 in
theorem nnreal_eq_lem_73 {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : AuxNs5949 n ω) :
    auxDef_8061 ω n = ω + Cone.auxDef_5939 n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp only [auxDef_8061, Cone.auxDef_5939, Pi.add_apply]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

open AuxNs1532 in
theorem zmod_of_nnreal_lem_8 (hW : auxDef_5356) {n : ℕ} {ρ' : Type} {A : aux_sym_1797 → ZMod (p ^ (n + 1))} {aux_sym_6930 : aux_sym_1797 → ρ'}
    {aux_sym_658 F₂ : aux_sym_1797 → ZMod (p ^ n)} {ω : ℕ → ℝ → ℝ≥0} (hω : AuxNs5949 n ω)
    (h_step_23599 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = aux_sym_658 o) (hU : AuxNs2909 (aux_sym_352 aux_sym_658 F₂))
    (hI : Indep (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), aux_sym_6930 o)) (aux_sym_352 aux_sym_658 F₂)) :
    (zmodPrimeNnrealDef_6 S n ω aux_sym_658 ⊞₂ zmodPrimeNnrealDef_6 S n ω F₂) ⊞₂ aux_sym_9505 W (aux_sym_352 A aux_sym_6930) =
      (zmodPrimeNnrealDef_6 S n (auxDef_8061 ω n) aux_sym_658 ⊞₂ zmodPrimeNnrealDef_6 S n ω F₂) ⊞₂ aux_sym_9505 W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), aux_sym_6930 o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Z : aux_sym_1797 → ZMod p × ρ' := fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), aux_sym_6930 o) with aux_sym_5944
  have hL : AuxNs2909 aux_sym_658 := hU.aux_decl_90
  have h_step_39879 : zmodPrimeNnrealDef_6 S n (Cone.auxDef_5939 n 1) aux_sym_658 = aux_sym_9505 W aux_sym_658 := by
    rw [Cone.aux_lem_7330 S hW le_rfl hL]
    congr 1
    funext o
    simp [Function.comp, aux_sym_27]
  have h_step_10613 : Indep aux_sym_658 Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : aux_sym_9505 W (aux_sym_352 A aux_sym_6930) = aux_sym_9505 W aux_sym_658 ⊞₂ aux_sym_9505 W Z := by
    have h1 : aux_sym_9505 W (aux_sym_352 A aux_sym_6930) = aux_sym_9505 W (aux_sym_352 aux_sym_658 Z) := by
      apply aux_eq_lem_12077
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have h_step_42651 : A o = A o' := eq_of_zmod_lem_29 ((h_step_23599 o).trans (h1.trans (h_step_23599 o').symm)) h3
        show (A o, aux_sym_6930 o) = (A o', aux_sym_6930 o')
        rw [h_step_42651, h4]
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        show (aux_sym_658 o, (((((A o)).val / p ^ n : ℕ) : ZMod p), aux_sym_6930 o)) = (aux_sym_658 o', (((((A o')).val / p ^ n : ℕ) : ZMod p), aux_sym_6930 o'))
        rw [← h_step_23599 o, ← h_step_23599 o', h1, h2]
    rw [h1, (aux_sym_9780 h_step_10613).1]
  have hB : zmodPrimeNnrealDef_6 S n (auxDef_8061 ω n) aux_sym_658 = zmodPrimeNnrealDef_6 S n ω aux_sym_658 ⊞₂ aux_sym_9505 W aux_sym_658 := by
    rw [nnreal_eq_lem_73 hω, Cone.aux_eq_lem_14879 S hω nnreal_lem_6 hL, h_step_39879]
  obtain ⟨ℒ, h_step_50765, hmem, hfix, -⟩ := S.eq_zero_of_zmod_lem_25 (AuxNs2909.aux_sym_2781 hU)
  have hu : zmodPrimeNnrealDef_6 S n ω aux_sym_658 ∈ ℒ := hmem 0 _ (Cone.aux_sym_6999 S hω)
  have hw : zmodPrimeNnrealDef_6 S n ω F₂ ∈ ℒ := hmem 1 _ (Cone.aux_sym_6999 S hω)
  have hf : aux_sym_9505 W aux_sym_658 ∈ ℒ := h_step_39879 ▸ hmem 0 _ (Cone.aux_sym_6999 S nnreal_lem_6)
  have aux_sym_7047 : auxDef_10189 (fun o (α : Fin 2) => ![aux_sym_658, F₂] α o) (aux_sym_352 aux_sym_658 F₂) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have h_step_23151 : ∀ x ∈ ℒ, aux_sym_34 (aux_sym_352 aux_sym_658 F₂) x := fun x hx => (hfix x hx).2.mono aux_sym_7047
  have key := (dist_eq_lem_62 (W := W) hI (aux_lem_13361 hI.1) (aux_sym_9660 hI.1) (h_step_23151 _ hf)
    (h_step_23151 _ (h_step_50765.box _ hu _ hw))).2
  rw [hA, hB]
  calc (zmodPrimeNnrealDef_6 S n ω aux_sym_658 ⊞₂ zmodPrimeNnrealDef_6 S n ω F₂) ⊞₂ (aux_sym_9505 W aux_sym_658 ⊞₂ aux_sym_9505 W Z)
      = (aux_sym_9505 W Z ⊞₂ aux_sym_9505 W aux_sym_658) ⊞₂ (zmodPrimeNnrealDef_6 S n ω aux_sym_658 ⊞₂ zmodPrimeNnrealDef_6 S n ω F₂) := by
        rw [aux_sym_7494 (aux_sym_9505 W aux_sym_658) (aux_sym_9505 W Z), aux_sym_7494]
    _ = aux_sym_9505 W Z ⊞₂ (aux_sym_9505 W aux_sym_658 ⊞₂ (zmodPrimeNnrealDef_6 S n ω aux_sym_658 ⊞₂ zmodPrimeNnrealDef_6 S n ω F₂)) := key.symm
    _ = (aux_sym_9505 W aux_sym_658 ⊞₂ (zmodPrimeNnrealDef_6 S n ω aux_sym_658 ⊞₂ zmodPrimeNnrealDef_6 S n ω F₂)) ⊞₂ aux_sym_9505 W Z := aux_sym_7494 _ _
    _ = ((zmodPrimeNnrealDef_6 S n ω aux_sym_658 ⊞₂ aux_sym_9505 W aux_sym_658) ⊞₂ zmodPrimeNnrealDef_6 S n ω F₂) ⊞₂ aux_sym_9505 W Z := by
        rw [← h_step_50765.aux_lem_58 hf hu hw, aux_sym_7494 (aux_sym_9505 W aux_sym_658) (zmodPrimeNnrealDef_6 S n ω aux_sym_658)]



theorem of_zmod_nnreal_lem_73 (hW : auxDef_5356) {n : ℕ} {ρ' : Type} {A B : aux_sym_1797 → ZMod (p ^ (n + 1))} {aux_sym_6930 : aux_sym_1797 → ρ'}
    {aux_sym_658 F₂ : aux_sym_1797 → ZMod (p ^ n)} {a a₀ c : ℕ → ℝ → ℝ≥0} (ha₀ : AuxNs5949 n a₀) (hc : AuxNs5949 n c)
    (h_step_54194 : ∀ i, ∀ μ ∈ aux_decl_165 p, a i μ = (a₀ + Cone.auxDef_5939 (n + 1) (1 : ℝ → ℝ≥0)) i μ)
    (h_step_15003 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = aux_sym_658 o) (h_step_14209 : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = F₂ o)
    (hU : AuxNs2909 (aux_sym_352 A B)) (hI : Indep aux_sym_6930 (aux_sym_352 A B)) :
    (zmodPrimeNnrealDef_6 S (n + 1) a A ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c B) ⊞₂ aux_sym_9505 W aux_sym_6930 =
      (zmodPrimeNnrealDef_6 S n a₀ aux_sym_658 ⊞₂ zmodPrimeNnrealDef_6 S n c F₂) ⊞₂ aux_sym_9505 W (aux_sym_352 A aux_sym_6930) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hA : AuxNs2909 A := hU.aux_decl_90
  have hB : AuxNs2909 B := (hU.comp (aux_lem_18682 (Equiv.prodComm _ _))).aux_decl_90
  have ha₀' : AuxNs5949 (n + 1) a₀ :=
    ⟨ha₀.1, ha₀.2.1, ha₀.2.2.1, fun m hm => ha₀.2.2.2 m (by omega)⟩
  have hc' : AuxNs5949 (n + 1) c :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  have h_step_39879 : zmodPrimeNnrealDef_6 S (n + 1) (Cone.auxDef_5939 (n + 1) 1) A = aux_sym_9505 W A := by
    rw [Cone.aux_lem_7330 S hW le_rfl hA]
    congr 1
    funext o
    simp [Function.comp, aux_sym_27]
  have hPa : zmodPrimeNnrealDef_6 S (n + 1) a A = zmodPrimeNnrealDef_6 S (n + 1) a₀ A ⊞₂ aux_sym_9505 W A := by
    rw [Cone.aux_eq_lem_9027 S h_step_54194, Cone.aux_eq_lem_14879 S ha₀' nnreal_lem_6 hA, h_step_39879]
  have aux_sym_10627 : zmodPrimeNnrealDef_6 S (n + 1) a₀ A = zmodPrimeNnrealDef_6 S n a₀ aux_sym_658 := by
    rw [(Cone.aux_eq_lem_12799 S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    funext o
    simp [Function.comp, aux_sym_27, h_step_15003]
  have aux_sym_2239 : zmodPrimeNnrealDef_6 S (n + 1) c B = zmodPrimeNnrealDef_6 S n c F₂ := by
    rw [(Cone.aux_eq_lem_12799 S hc (Nat.le_succ n) hB).2]
    congr 1
    funext o
    simp [Function.comp, aux_sym_27, h_step_14209]
  have h_step_10155 : Indep A aux_sym_6930 := hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h)
  have hF : aux_sym_9505 W (aux_sym_352 A aux_sym_6930) = aux_sym_9505 W A ⊞₂ aux_sym_9505 W aux_sym_6930 := (aux_sym_9780 h_step_10155).1
  obtain ⟨ℒ, h_step_50765, hmem, hfix, -⟩ := S.eq_zero_of_zmod_lem_25 (AuxNs2909.aux_sym_2781 hU)
  have hu : zmodPrimeNnrealDef_6 S (n + 1) a₀ A ∈ ℒ := hmem 0 _ (Cone.aux_sym_6999 S ha₀')
  have hw : zmodPrimeNnrealDef_6 S (n + 1) c B ∈ ℒ := hmem 1 _ (Cone.aux_sym_6999 S hc')
  have hf : aux_sym_9505 W A ∈ ℒ := h_step_39879 ▸ hmem 0 _ (Cone.aux_sym_6999 S nnreal_lem_6)
  have aux_sym_7047 : auxDef_10189 (fun o (α : Fin 2) => ![A, B] α o) (aux_sym_352 A B) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have h_step_23151 : ∀ x ∈ ℒ, aux_sym_34 (aux_sym_352 A B) x := fun x hx => (hfix x hx).2.mono aux_sym_7047
  have key := (dist_eq_lem_62 (W := W) hI (aux_lem_13361 hI.1) (aux_sym_9660 hI.1) (h_step_23151 _ hf)
    (h_step_23151 _ (h_step_50765.box _ hu _ hw))).2
  rw [hPa, ← aux_sym_10627, ← aux_sym_2239, hF]
  set u := zmodPrimeNnrealDef_6 S (n + 1) a₀ A
  set w := zmodPrimeNnrealDef_6 S (n + 1) c B
  calc ((u ⊞₂ aux_sym_9505 W A) ⊞₂ w) ⊞₂ aux_sym_9505 W aux_sym_6930 = (aux_sym_9505 W A ⊞₂ (u ⊞₂ w)) ⊞₂ aux_sym_9505 W aux_sym_6930 := by
        rw [aux_sym_7494 u (aux_sym_9505 W A), h_step_50765.aux_lem_58 hf hu hw]
    _ = aux_sym_9505 W aux_sym_6930 ⊞₂ (aux_sym_9505 W A ⊞₂ (u ⊞₂ w)) := aux_sym_7494 _ _
    _ = (aux_sym_9505 W aux_sym_6930 ⊞₂ aux_sym_9505 W A) ⊞₂ (u ⊞₂ w) := key
    _ = (u ⊞₂ w) ⊞₂ (aux_sym_9505 W A ⊞₂ aux_sym_9505 W aux_sym_6930) := by rw [aux_sym_7494 (aux_sym_9505 W aux_sym_6930) (aux_sym_9505 W A), aux_sym_7494]


end Cone

end aux_sym_9833.AuxNs1439
