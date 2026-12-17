module

public import Proofs.Measure.MeasureFilterNnrealEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4037
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {i j n : ℕ}

def auxDef_12042 (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (aux_sym_27 p j) (aux_sym_3771 h)
theorem aux_surjective_lem_63 (h : j ≤ n) : Function.Surjective (auxDef_12042 (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (zmod_eq_lem_170 h x).trans hx
theorem zmod_iff_lem_5 (h : j ≤ n) (x : ZMod (p ^ n)) : auxDef_12042 h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (auxDef_12042 h), ← sub_zero x, ← aux_iff_lem_1135 h, sub_zero]
  rfl
theorem zmod_eq_lem_31 (h : j ≤ n) (m : ℕ) : aux_sym_27 p j (m : ZMod (p ^ n)) = m := by rw [zmod_eq_lem_170 h, map_natCast]

variable {E E' : aux_sym_1797 → ZMod (p ^ n)}
theorem aux_lem_6633 (h : j ≤ n) (hE : AuxNs2909 E) : AuxNs2909 (aux_sym_27 p j ∘ E) := hE.comp (zmod_lem_146 h)
theorem aux_lem_10117 (h : i ≤ n) (h' : j ≤ n) (hE : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 (aux_sym_352 (aux_sym_27 p i ∘ E) (aux_sym_27 p j ∘ E')) :=
  aux_sym_3104.2 ⟨aux_lem_6633 h hE.aux_decl_90, aux_lem_6633 h' hE.snd,
    hE.aux_lem_150.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem eq_of_zmod_lem_3 (h : j ≤ n) (E E' : aux_sym_1797 → ZMod (p ^ n)) :
    (aux_sym_27 p j ∘ fun ω => E ω + E' ω) = fun ω => (aux_sym_27 p j ∘ E) ω + (aux_sym_27 p j ∘ E') ω := funext fun _ => aux_sym_3771 h _ _
theorem zmod_lem_145 (h : j ≤ n) (E E' : aux_sym_1797 → ZMod (p ^ n)) :
    (aux_sym_27 p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (aux_sym_27 p j ∘ E) ω + (p : ZMod (p ^ j)) * (aux_sym_27 p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, aux_sym_3771 h, aux_sym_6601 h, zmod_eq_lem_31 h]

variable {x y : aux_sym_6687 W j}
theorem aux_lem_7278 (h : i ≤ j) (h' : j ≤ n) (x : aux_sym_6687 W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => aux_sym_7056 h h' _)
theorem eq_of_zmod_lem_344 (h : j ≤ n) (x : aux_sym_6687 W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (aux_iff_lem_1135 h _ _).2 (e ω))
theorem aux_lem_33210 (h : j ≤ n) (hx : AuxStruct273 x) : AuxStruct273 (x.up n) :=
  ⟨hx.eqv.comp (zmod_lem_146 h), fun _ hE => hx.aux_sym_3123 _ (aux_lem_6633 h hE)⟩
theorem aux_lem_32471 (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  rw [aux_sym_6687.up, eq_of_zmod_lem_3 h]
  exact le _ _ (aux_lem_10117 h h hE)
theorem eq_of_zmod_lem_99 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, AuxNs2909 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : AuxNs2909 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := of_zmod_lem_94 h β.isUnit
  simpa only [aux_sym_6687.up, Function.comp_def, aux_sym_6601 h, hβ] using hx β' _ (aux_lem_6633 h hE)
theorem aux_eq_lem_6288 (h : j ≤ n)
    (hx : ∀ L L', AuxNs2909 (aux_sym_352 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : AuxNs2909 (aux_sym_352 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [aux_sym_6687.up, zmod_lem_145 h]
  exact hx _ _ (aux_lem_10117 h h hE)
theorem eq_of_zmod_lem_239 (h : j ≤ n) (x y : aux_sym_6687 W j) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_5829 (x.up n) (y.up n) E₁ E₂ = aux_sym_5829 x y (aux_sym_27 p j ∘ E₁) (aux_sym_27 p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [aux_sym_4010, Function.comp_apply, aux_sym_3771 h, aux_sym_6601 h, zmod_eq_lem_31 h]

variable [W.IsDense]
theorem of_nnreal_lem_50 (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • aux_sym_9505 W E) :
    Le (x.up n) fun E => ϱ • aux_sym_9505 W E := fun E E' hE => by
  rw [aux_sym_6687.up, eq_of_zmod_lem_3 h]
  exact eq_of_nnreal_lem_301 hx le (aux_lem_6633 h hE.aux_decl_90) (hE.aux_lem_150.mono (fun _ _ => congrArg _) fun _ _ e => e) (aux_sym_27 p j)
theorem aux_lem_895 (h : j ≤ n) (hx : Eqv x) (le : Le x (aux_sym_9505 W)) : Le (x.up n) (aux_sym_9505 W) := by
  simpa only [one_smul] using of_nnreal_lem_50 h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem eq_of_nnreal_lem_74 (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : AuxNs2909 E) :
    aux_decl_243 W c (y.up n) E = aux_decl_243 W c y (aux_sym_27 p j ∘ E) :=
  eq_of_nnreal_lem_525 (aux_surjective_lem_63 h) hy c hE
theorem eq_of_nnreal_lem_336 {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (h_step_2350 : c ≤ ϱ) (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_decl_921 E (c • aux_sym_9505 W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (auxDef_6216 G).up n E := by
  have hj := j.le_succ.trans hn
  have u := aux_lem_10117 hn hj hE
  have maps : ∀ x, auxDef_12042 hj x = 0 → auxDef_12042 hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [zmod_iff_lem_5] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have aux_sym_1139 : ∀ y, auxDef_12042 hn y = 0 → ∃ x, auxDef_12042 hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (zmod_iff_lem_5 hn y).1 hy
      exact ⟨p ^ j * t, (zmod_iff_lem_5 hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : aux_sym_34 (auxDef_12042 hj ∘ E') (ϱ • G.up n E') := (aux_lem_5172 _).1.smul ϱ _ (hG.aux_sym_2841.eqv.aux_sym_35 u.snd)
  have low : (fun ω => auxDef_12042 hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (aux_sym_27 p (j + 1) ∘ E) ω + up p j ((aux_sym_27 p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← aux_sym_7056 j.le_succ hn, aux_sym_4322]
    exact congrFun (zmod_lem_145 hn E E') ω
  have drop := of_nnreal_lem_330 (aux_surjective_lem_63 hn) (aux_surjective_lem_63 hj) maps aux_sym_1139 hE c fix
  rw [low] at drop
  exact drop.trans (hG.eq_of_zmod_nnreal_lem_9 h h_step_2350 u)

end aux_sym_4249.aux_sym_1256.AuxNs4037
