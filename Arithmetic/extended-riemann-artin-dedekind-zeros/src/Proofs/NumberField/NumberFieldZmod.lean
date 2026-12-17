module

public import Proofs.Measure.MeasureNumberFieldIdealLe
public import Proofs.ZMod.ZmodCardInjective2
public import Proofs.NumberField.NumberFieldZmodCoprime

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_10207.AuxNs4925
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

def aux_sym_5138 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n) × aux_sym_8728 D M' ≃ aux_sym_8728 D (G.M 0) :=
  AuxNs1938.zmodDef_87 _ _ _ hM.symm

def auxDef_13236 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    aux_sym_1797 → aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n) :=
  fun ω => ((aux_sym_5138 G M' hM).symm (AuxNs1072.top G 0 ω)).1

def auxDef_6679 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) :
    aux_sym_1797 → aux_sym_8728 D M' :=
  fun ω => ((aux_sym_5138 G M' hM).symm (AuxNs1072.top G j ω)).2

namespace AuxNs3729

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_eq_lem_9664 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : aux_sym_1797) :
    AuxNs1072.top G j ω = aux_sym_5138 G M' hM (aux_sym_2158 G (fun k => G.X k ω),
      aux_sym_6769 G M' (fun k => G.X k ω) + aux_sym_9098 G M' (G.aux_sym_491 j ω) (G.aux_sym_1100 j ω)) := by
  funext d
  rw [zmod_eq_lem_2 G hπ, aux_sym_5138, AuxNs1938.zmod_eq_lem_221]
  simp only [aux_sym_2158, aux_sym_6769, aux_sym_9098, Pi.add_apply, ← Nat.cast_add, ZMod.val_natCast]
  obtain ⟨w, h_step_21501⟩ : ∃ w, w = aux_sym_10697 G (fun k => G.X k ω) d / (G.q₀ : ℕ) ^ G.n +
      (aux_sym_9084 G * (G.aux_sym_491 j ω d).val + (G.q₀ : ℕ) ^ aux_sym_3042 G * (G.aux_sym_1100 j ω d).val) := ⟨_, rfl⟩
  rw [← h_step_21501]
  have hL := Nat.mod_add_div (aux_sym_10697 G (fun k => G.X k ω) d) ((G.q₀ : ℕ) ^ G.n)
  have hw := Nat.mod_add_div w M'
  have key : aux_sym_10697 G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * aux_sym_9084 G * (G.aux_sym_491 j ω d).val + G.S * (G.aux_sym_1100 j ω d).val =
      aux_sym_10697 G (fun k => G.X k ω) d % (G.q₀ : ℕ) ^ G.n + (G.q₀ : ℕ) ^ G.n * (w % M') + G.M 0 * (w / M') := by
    rw [hM, aux_eq_lem_11036]
    zify at hL hw h_step_21501 ⊢
    linear_combination -hL - ((G.q₀ : ℕ) : ℤ) ^ G.n * hw - ((G.q₀ : ℕ) : ℤ) ^ G.n * h_step_21501
  rw [key, Nat.cast_add _ (G.M 0 * (w / M')), Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem aux_eq_lem_8784 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (ω : aux_sym_1797) : auxDef_13236 G M' hM ω = aux_sym_2158 G (fun k => G.X k ω) := by
  unfold auxDef_13236
  rw [aux_eq_lem_9664 G hπ M' hM 0 ω, Equiv.symm_apply_apply]

theorem aux_eq_lem_4541 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : aux_sym_1797) :
    auxDef_6679 G M' hM j ω = aux_sym_6769 G M' (fun k => G.X k ω) + aux_sym_9098 G M' (G.aux_sym_491 j ω) (G.aux_sym_1100 j ω) := by
  unfold auxDef_6679
  rw [aux_eq_lem_9664 G hπ M' hM j ω, Equiv.symm_apply_apply]

end AuxNs3729

theorem aux_lem_31301 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    AuxNs2909 (fun ω => (auxDef_13236 G M' hM ω, auxDef_6679 G M' hM 0 ω, auxDef_6679 G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) := by
  classical
  have hM' := AuxNs3729.aux_eq_lem_4431 G hM
  have h1 := (aux_sym_3104 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω)))).mp G.aux_sym_4795
  have h2 := (aux_sym_3104 (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω)))).mp h1.2.1
  have h3 := (aux_sym_3104 (E := G.R) (E' := fun ω (i : Fin G.N) => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω))).mp h2.2.1
  have aux_sym_6804 : 0 < G.N := by omega
  have hN1 : 1 < G.N := by omega
  let aux_sym_4129 : (Fin G.N → aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀) → (aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀) × (aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀) :=
    fun f => (f ⟨0, aux_sym_6804⟩, f ⟨1, hN1⟩)
  have hbij : Function.Bijective aux_sym_4129 := by
    constructor
    · intro f g hfg
      funext i
      obtain ⟨v, aux_sym_6589⟩ := i
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · exact congrArg Prod.fst hfg
      · exact congrArg Prod.snd hfg
    · intro q
      refine ⟨fun i => if i.1 = 0 then q.1 else q.2, ?_⟩
      simp [aux_sym_4129]
  have hcp : AuxNs2909 (aux_sym_352 (fun ω => (G.aux_sym_491 0 ω, G.aux_sym_1100 0 ω)) (fun ω => (G.aux_sym_491 1 ω, G.aux_sym_1100 1 ω))) :=
    aux_sym_1069.aux_lem_17925 h3.2.1 (Equiv.ofBijective aux_sym_4129 hbij)
  obtain ⟨hc0, hc1, h_step_23286⟩ := aux_sym_3104.mp hcp
  have hV0 := AuxNs3729.aux_lem_19962 G hn hM'.symm (R := G.aux_sym_491 0) (Z := G.aux_sym_1100 0) hc0
  have hV1 := AuxNs3729.aux_lem_19962 G hn hM'.symm (R := G.aux_sym_491 1) (Z := G.aux_sym_1100 1) hc1
  have h_step_2933 : Indep (fun ω => AuxNs3729.aux_sym_9098 G M' (G.aux_sym_491 0 ω) (G.aux_sym_1100 0 ω))
      (fun ω => AuxNs3729.aux_sym_9098 G M' (G.aux_sym_491 1 ω) (G.aux_sym_1100 1 ω)) :=
    h_step_23286.mono (fun ω ω' e => by obtain ⟨aux_sym_10896, aux_sym_8738⟩ := Prod.mk.inj e; simp only [aux_sym_10896, aux_sym_8738])
      (fun ω ω' e => by obtain ⟨aux_sym_10896, aux_sym_8738⟩ := Prod.mk.inj e; simp only [aux_sym_10896, aux_sym_8738])
  have h_step_29830 := aux_sym_3104.mpr ⟨hV0, hV1, h_step_2933⟩
  have h_step_5023 : Indep (fun ω (k : Fin G.n) => G.X k ω) (aux_sym_352 (fun ω => AuxNs3729.aux_sym_9098 G M' (G.aux_sym_491 0 ω) (G.aux_sym_1100 0 ω))
      (fun ω => AuxNs3729.aux_sym_9098 G M' (G.aux_sym_491 1 ω) (G.aux_sym_1100 1 ω))) :=
    h1.2.2.mono (aux_sym_1069.aux_lem_22342 _) (fun ω ω' e => by
      have aux_sym_7858 := congrArg (fun p => p.2.2) e
      have aux_sym_10896 := congrFun aux_sym_7858 ⟨0, aux_sym_6804⟩
      have aux_sym_8738 := congrFun aux_sym_7858 ⟨1, hN1⟩
      obtain ⟨h_step_39382, h_step_17386⟩ := Prod.mk.inj aux_sym_10896
      obtain ⟨aux_sym_1800, h_step_46001⟩ := Prod.mk.inj aux_sym_8738
      simp only at h_step_39382 h_step_17386 aux_sym_1800 h_step_46001
      simp only [aux_sym_352, h_step_39382, h_step_17386, aux_sym_1800, h_step_46001])
  let cF : (∀ k : Fin G.n, aux_sym_8728 D (G.aux_sym_10933 k)) → aux_sym_8728 D M' :=
    fun x d => ((AuxNs3729.aux_sym_2133 G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')
  have h_step_45126 := Indep.aux_sym_4519 h_step_29830 h_step_5023.symm fun x => Equiv.addRight (cF x, cF x)
  have h_step_22216 : AuxNs2909 (fun ω => AuxNs3729.auxDef_779 G (fun k : Fin G.n => G.X k ω)) :=
    h1.1.comp (aux_lem_30302 _ (AuxNs3729.aux_surjective_lem_59 G hn))
  have hind := h_step_45126.2.symm.mono (Y := fun ω => AuxNs3729.auxDef_779 G (fun k : Fin G.n => G.X k ω))
    (fun ω ω' e => congrArg (AuxNs3729.auxDef_779 G) e) (aux_sym_1069.aux_lem_22342 _)
  have hP := aux_sym_3104.mpr ⟨h_step_22216, h_step_45126.1, hind⟩
  let h_step_35479 : (aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, aux_sym_8728 D (G.aux_sym_10933 k.1))) ×
      (aux_sym_8728 D M' × aux_sym_8728 D M') ≃ aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n) × aux_sym_8728 D M' × aux_sym_8728 D M' ×
        (∀ k : {k : Fin G.n // 1 ≤ k.1}, aux_sym_8728 D (G.aux_sym_10933 k.1)) :=
    { toFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hU := aux_sym_1069.aux_lem_17925 hP h_step_35479
  have heq : (fun ω => (auxDef_13236 G M' hM ω, auxDef_6679 G M' hM 0 ω, auxDef_6679 G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) = fun ω => h_step_35479 (aux_sym_352
        (fun ω => AuxNs3729.auxDef_779 G (fun k : Fin G.n => G.X k ω))
        (fun ω => (Equiv.addRight (cF fun k : Fin G.n => G.X k ω, cF fun k : Fin G.n => G.X k ω))
          ((aux_sym_352 (fun ω => AuxNs3729.aux_sym_9098 G M' (G.aux_sym_491 0 ω) (G.aux_sym_1100 0 ω))
            (fun ω => AuxNs3729.aux_sym_9098 G M' (G.aux_sym_491 1 ω) (G.aux_sym_1100 1 ω))) ω)) ω) := by
    funext ω
    have hc : AuxNs3729.aux_sym_6769 G M' (fun k => G.X k ω) = cF fun k : Fin G.n => G.X k ω := by
      funext d
      simp only [AuxNs3729.aux_sym_6769, cF, AuxNs3729.aux_eq_lem_4632]
    have he : AuxNs3729.aux_sym_2158 G (fun k => G.X k ω) = (AuxNs3729.auxDef_779 G fun k : Fin G.n => G.X k ω).1 := by
      funext d
      simp only [AuxNs3729.aux_sym_2158, AuxNs3729.aux_eq_lem_4632]
      rfl
    rw [AuxNs3729.aux_eq_lem_8784 G hπ M' hM, AuxNs3729.aux_eq_lem_4541 G hπ M' hM, AuxNs3729.aux_eq_lem_4541 G hπ M' hM, hc, he]
    simp only [h_step_35479, Equiv.coe_fn_mk, aux_sym_352, Equiv.coe_addRight, Prod.mk_add_mk, add_comm]
    rfl
  rw [heq]
  exact hU

end aux_sym_10207.AuxNs4925
