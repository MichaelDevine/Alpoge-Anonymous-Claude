module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.ZMod.RingHomZmodSum
public import Proofs.Galois.GaloisNumberFieldMatrixEq26
public import Proofs.Measure.MeasurableMeasureIntegrableLe84

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def algHomNnrealDef_5 {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = β then a i.1 else 0

open Classical in
def algHomDef_44 {g : aux_sym_6503} (σ : L ≃ₐ[ℚ] L) (A B : AuxNs38 g) : (L ≃ₐ[ℚ] L) → AuxNs38 g := fun τ' =>
  { φ := fun _ => 1
    f := fun i => (if τ' = 1 then A.f i else 0) + (if τ' = σ then B.f i else 0)
    fld_1363 := fun _ => le_rfl
    φ_one := fun _ _ => rfl }

namespace MeasureGaloisNs73

theorem sum_le_lem_240 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end MeasureGaloisNs73

namespace AuxNs1686
variable (w : AuxNs1686 L)

abbrev AuxNs3532 (sc : AuxStruct286) (q : ℕ) [NeZero q] (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Type :=
  ∀ τ' : L ≃ₐ[ℚ] L, w.AuxNs3805 sc τ' q (a τ')

def aux_sym_8035 {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.AuxNs3532 sc q a)
    (X : aux_sym_1797 → aux_sym_8728 w.D q) : w.W.M.F :=
  aux_sym_4518 Finset.univ fun τ' => (J τ').Y X

def algHomNnrealFinsetDef {σ : Type} [Fintype σ] {sc : AuxStruct286} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3532 sc (q α) (a α)) (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) :
    w.W.M.F :=
  aux_sym_4518 Finset.univ fun α => w.aux_sym_8035 (J α) (X α)

theorem eq_of_alg_hom_lem_149 (τ : L ≃ₐ[ℚ] L) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 w.D q) (o : aux_sym_1797) :
    w.algHomDef_175 τ X o = τ • w.algHomDef_175 1 X o := by
  simp only [algHomDef_175]
  rw [eq_of_alg_hom_lem_234 w.toExt τ, eq_of_alg_hom_lem_234 w.toExt 1, one_smul]

theorem alg_hom_bijective_lem {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) :
    Function.Bijective (sumDef_37 (w.aux_decl_33 1)
      (fun τ' : L ≃ₐ[ℚ] L => (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :=
  bijective_of_ring_hom_zmod_lem (w.fld_1709 P hP) (w.ring_hom_zmod_fld P hP n) (w.aux_decl_33 1)

theorem alg_hom_zmod_exists_lem_4 {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ)
    {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : AuxNs2909 fun o α => X α o) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.algHomDef_175 1 (X α)) := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let aux_sym_8633 : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (aux_sym_8633 k) := fun k => inferInstanceAs (NeZero (q k.1))
  let h_step_37953 : (k : ν × w.D) → aux_sym_1797 → ZMod (aux_sym_8633 k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → aux_sym_8728 w.D (q α)) ≃ ((k : ν × w.D) → ZMod (aux_sym_8633 k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_step_18364 : AuxNs2909 fun o k => h_step_37953 k o := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX e
  obtain ⟨aux_sym_3322, h_step_50981, h_step_36968⟩ := aux_sym_9833.zmod_le_lem_6 (σ := ν × w.D) (q := aux_sym_8633) (X := h_step_37953) h_step_18364 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → aux_sym_8728 w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : aux_sym_1797 → ν → aux_sym_8728 w.D m := fun o => e' fun k => aux_sym_3322 k o
  have hY : AuxNs2909 Y := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_50981 e'
  let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hP n
  refine ⟨fun i o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (Y o i.1) i.2, ?_, fun α τ' => ?_⟩
  · convert of_ring_hom_zmod_lem_2 (w.aux_decl_33 1) aux_sym_6104 hb hY
  · have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hP]; rfl
    have hsub : ∀ o, sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (Y o α) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X α) o) →
        ∃ j : w.D, aux_sym_3322 (α, j) o ≠ aux_sym_4713 m (aux_sym_4249.aux_sym_1256.aux_sym_1850 (h_step_37953 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_step_21084 : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [h_step_21084, hrd]
      simp only [sumDef_37, aux_sym_6104, algHomDef_175, aux_sym_9833.Field.aux_sym_1850, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc aux_sym_297 (fun o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (Y o α) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X α) o))
        ≤ aux_sym_297 (fun o => ∃ j : w.D, aux_sym_3322 (α, j) o ≠ aux_sym_4713 m (aux_sym_4249.aux_sym_1256.aux_sym_1850 (h_step_37953 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, aux_sym_297 (fun o => aux_sym_3322 (α, j) o ≠ aux_sym_4713 m (aux_sym_4249.aux_sym_1256.aux_sym_1850 (h_step_37953 (α, j))) o) :=
          MeasureGaloisNs73.sum_le_lem_240 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (h_step_36968 (α, j)).trans ?_
          have h_step_17208 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h_step_17208 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
