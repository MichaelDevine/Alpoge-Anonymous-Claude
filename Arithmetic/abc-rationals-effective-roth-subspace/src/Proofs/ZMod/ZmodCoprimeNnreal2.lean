import Proofs.Metric.ZmodDistExpDefs2
import Proofs.General.AuxLemmas1340

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

private theorem zmod_lem_16 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit ((q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)

private theorem aux_eq_lem_836 {Γ : Type} (g h : aux_sym_4202) (X : aux_sym_1797 → Γ) :
    aux_decl_574 (g * h * g⁻¹) (aux_decl_574 g X) = aux_decl_574 g (aux_decl_574 h X) := by
  funext ω
  change X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

section AuxNs972
variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

private def zmodDef_176 (u c : ι → ZMod N) : (AuxStruct196 dep → ZMod N) →+ (AuxStruct196 dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (G.aux_sym_788.aux_sym_73 β) * v (β, true)
    | (β, true) => u (G.aux_sym_788.aux_sym_73 β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem surjective_of_zmod_lem_2 (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (zmodDef_176 (dep := dep) u c) := by
  intro w
  let x : aux_sym_788 dep → ZMod N := fun β => ((hu (G.aux_sym_788.aux_sym_73 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.aux_sym_788.aux_sym_73 β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (G.aux_sym_788.aux_sym_73 β) * x β + c (G.aux_sym_788.aux_sym_73 β) * x β = w (β, false)
    ring
  · change u (G.aux_sym_788.aux_sym_73 β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem zmod_lem_61 (aux_sym_9930 : ι → ℕ) (z : ι → ℤ)
    (E : AuxStruct196 dep → aux_sym_1797 → ZMod N) (ω : aux_sym_1797) :
    (fun α => zmodDef_266 q aux_sym_9930 z E α ω) =
      zmodDef_176 (fun l => (q : ZMod N) ^ aux_sym_9930 l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

end AuxNs972

theorem aux_lem_4909 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (S : AuxNs2854 d n) {dep : ι → ℕ} {F : AuxStruct196 dep → auxDef_3536} {z : ι → ℤ}
    {g : aux_sym_4202} {y : A.M.F} {e p p' m : ℝ} (hF : ∀ α, Loc (F α))
    (hoff : auxDef_8549 (auxDef_14037 g F) (G.aux_sym_53 dep z F) p')
    (hy : AuxNs114.auxDef_12039 S F y e (p + p') m) : AuxNs114.auxDef_12039 S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aux_sym_2714, aux_sym_5349, aux_sym_10800, -⟩ :=
      aux_lem_26229
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P h_step_42658 h_step_55255 E hE => ?_⟩
  let N := (P : ℕ) ^ n
  have h_step_5022 := aux_sym_2714 _ (auxDef_14037 g F) (G.aux_sym_53 dep z F) _ p p' (aux_sym_5349 _ F E p hE hF g) hoff
  let Φ := zmodDef_176 (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l : ℤ) : ZMod N)
  have hcast : ∀ ω, Φ (fun α => ((G.aux_sym_53 dep z F α ω : ℤ) : ZMod N)) =
      fun α => ((F α ω : ℤ) : ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false) + z (G.aux_sym_788.aux_sym_73 β) • F (β, true)) ω : ℤ) : ZMod N) +
          ((-z (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod N) * ((F (β, true) ω : ℤ) : ZMod N) =
        ((F (β, false) ω : ℤ) : ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P h_step_42658 h_step_55255 _ <|
    aux_sym_10800 _ (G.aux_sym_53 dep z F) (fun α => aux_decl_574 g (E α)) (p + p') F Φ h_step_5022
      (surjective_of_zmod_lem_2 _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((aux_eq_lem_836 g h (E α)).trans (congrArg (aux_decl_574 g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rwa [show A.auxDef_6224 P (g⁻¹ • y) = g⁻¹ • A.auxDef_6224 P y from aux_sym_279.aux_lem_31005 P g⁻¹ y,
      _root_.dist_smul]

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N q : ℕ} [NeZero N]

theorem of_zmod_lem_145 (aux_sym_9930 : ι → ℕ) (z : ι → ℤ) (E : AuxStruct196 dep → aux_sym_1797 → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : AuxNs2909 fun ω α => E α ω) :
    AuxNs2909 fun ω α => zmodDef_266 q aux_sym_9930 z E α ω := by
  have hs := surjective_of_zmod_lem_2 (dep := dep) (fun l => (q : ZMod N) ^ aux_sym_9930 l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert hE.comp (aux_sym_1256.aux_lem_30302 _ hs) using 1
  funext ω
  exact zmod_lem_61 aux_sym_9930 z E ω

omit [DecidableEq ι] [Fintype ι] in
theorem eq_of_zmod_lem_313 (aux_sym_9930 : ι → ℕ) (z : ι → ℤ) (E : AuxStruct196 dep → aux_sym_1797 → ZMod N)
    (hq : IsUnit (q : ZMod N)) (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ aux_sym_9930 l * y l = z l) :
    G.aux_sym_53 dep y (zmodDef_266 q aux_sym_9930 0 E) = zmodDef_266 q aux_sym_9930 z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (G.aux_sym_788.aux_sym_73 β) : ZMod N) * E (β, true) ω +
        y (G.aux_sym_788.aux_sym_73 β) * ((q : ZMod N) ^ aux_sym_9930 (G.aux_sym_788.aux_sym_73 β) * E (β, true) ω) =
      E (β, false) ω + (z (G.aux_sym_788.aux_sym_73 β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

end Frame

namespace AuxNs97
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ)

theorem of_nnreal_lem_77 (z : ι → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (b : ℝ) :
    a.auxDef_6700 (a.nnrealDef_164 z s t b) := by
  intro P hP h_step_8840 E hE h hh
  have hF := of_zmod_lem_145 a.fld_2222 z E (zmod_lem_16 h_step_8840 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => aux_decl_574 h (zmodDef_266 a.q a.fld_2222 z E α)) =
      zmodDef_266 a.q a.fld_2222 z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change aux_decl_574 h (E (β, false)) ω + _ * aux_decl_574 h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * aux_decl_574 h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.fld_1627 P (zmodDef_266 a.q a.fld_2222 z E) (G.wt dep s t)).step b) =
    (K.level.fld_1627 P (zmodDef_266 a.q a.fld_2222 z E) (G.wt dep s t)).step b
  rw [← AuxStruct53.aux_sym_4406, ← AuxStruct53.aux_eq_lem_22, hz.aux_sym_2144 _ _ h hF, hfix]

theorem eval_lem_15 {α : Type} (U : α → zmodDef_171 A n (AuxStruct196 dep)) (x : aux_sym_7815 α)
    (hU : ∀ i, a.auxDef_6700 (U i)) :
    a.auxDef_6700 fun P E => x.eval fun i => U i P E := by
  intro P hP h_step_8840 E hE h hh
  induction x with
  | atom i => exact hU i P hP h_step_8840 E hE h hh
  | sup x y ihx ihy => exact (AuxStruct26.Hom.aux_sym_1511 _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (AuxStruct26.Hom.aux_eq_lem_2067 _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end AuxNs97

end aux_sym_4781.AuxStruct286
