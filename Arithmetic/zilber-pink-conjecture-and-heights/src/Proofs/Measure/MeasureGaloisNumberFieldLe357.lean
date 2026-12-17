module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Galois.GaloisNumberFieldDistLe40
public import Proofs.ZMod.ZmodPrimeNnreal40
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Measure.MeasureSubgroupZmodEq3
public import Proofs.Measure.MeasureZmodFilterLe30

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem dist_le_of_alg_hom_zmod_lem_2 {sc : AuxStruct286} (hω : w.AuxStruct101 sc.ω) (hc : w.aux_sym_9065 ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, AuxNs5949 sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → aux_sym_1797 → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.AuxNs6522 sc a V x) (hx' : w.AuxNs6522 sc a V' x') {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Loc Z) (h_step_18853 : AuxNs2909 Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, aux_sym_297 (fun t => V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E V ∧ Indep (fun t i => E i t) Z) :
    dist (x' ⊞₂ aux_sym_9505 w.W Z) (x ⊞₂ aux_sym_9505 w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have he : 0 < sc.e := sc.aux_sym_1729
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.aux_sym_27 P x' ⊞₂ w.aux_sym_27 P (aux_sym_9505 w.W Z)) (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤ 2 * sc.e := by
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hx'.2.2 hx.2.2) (by norm_num) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.aux_sym_5458 := hω hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have h_step_344 : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P hP).1
    obtain ⟨E, ⟨h_step_50981, h_step_41553⟩, h_step_26938⟩ := hE P hP
    have h_step_44034 : m < (P : ℕ) := by exact_mod_cast hml.trans_le h_step_344
    have hcop : Nat.Coprime m ((P : ℕ) ^ sc.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm h_step_44034)))
    set u : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ sc.n))ˣ := fun _ => ZMod.unitOfCoprime m hcop with hu
    have hu' : ∀ i, ((u i : (ZMod ((P : ℕ) ^ sc.n))ˣ) : ZMod ((P : ℕ) ^ sc.n)) = (m : ZMod ((P : ℕ) ^ sc.n)) :=
      fun i => ZMod.coe_unitOfCoprime m hcop
    set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ sc.n) := fun i c => w.aux_sym_3555 P sc.n (i.2 • κ i.1 c) with hκ'
    set E' : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n) :=
      fun i o => (u i : ZMod ((P : ℕ) ^ sc.n)) * E i o + κ' i (Z o) with h_step_42058
    have hs₁ := Indep.aux_sym_4519 h_step_50981 h_step_26938 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (u i)
    have hs₂ := Indep.aux_sym_4519 hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
    have h_step_44198 : AuxNs2909 (fun o i => E' i o) := hs₂.1
    have h_step_34122 : ∀ α τ', aux_sym_297 (fun o => E' (α, τ') o ≠ w.aux_sym_3555 P sc.n (τ' • V' α o)) ≤ sc.τ := by
      intro α τ'
      have hb := aux_sym_4249.aux_sym_1256.AuxNs1721.aux_le_lem_2945 (h_step_41553 α τ') (hV' α) (A := fun o =>
        E' (α, τ') o ≠ w.aux_sym_3555 P sc.n (τ' • V' α o)) (fun o h1 h2 => by
          simp only [not_not, ne_eq] at h1 h2 ⊢
          have aux_sym_6589 : τ' • ((m : 𝓞 L)) = (m : 𝓞 L) := by
            first
              | (rw [← nsmul_one, smul_comm, smul_one])
              | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ') m
          rw [h2, smul_add, smul_mul', map_add, w.aux_eq_lem_5339 hSp, aux_sym_6589, w.zmod_eq_lem_144 hSp, ← h1]
          simp only [h_step_42058, hκ', hu'])
      linarith
    have d₁ := h₁ E' ⟨h_step_44198, h_step_34122⟩
    have d₂ := h₂ E ⟨h_step_50981, fun α τ' => (h_step_41553 α τ').trans (by linarith)⟩
    have hcone : (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E' i)) ⊞₂ aux_sym_9505 (w.A.res P) Z =
        (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) ⊞₂ aux_sym_9505 (w.A.res P) Z := by
      have key := zmod_of_nnreal_lem_23 (w.sys P h7) hs (fun i μ _ => ha i 0 μ) u κ' h_step_50981 h_step_26938
      have aux_sym_4918 := congrArg (w.core P).aux_decl_62 key
      erw [(w.core P).aux_eq_lem_1073, (w.core P).aux_eq_lem_1073, (w.core P).aux_eq_lem_12468 aux_sym_5944] at aux_sym_4918
      simp only [Cone.aux_decl_413, aux_sym_9833.eq_of_finset_lem_235] at aux_sym_4918
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
      exact aux_sym_4918
    rw [w.aux_eq_lem_15641 hSp aux_sym_5944]
    calc dist (w.aux_sym_27 P x' ⊞₂ aux_sym_9505 (w.A.res P) Z) (w.aux_sym_27 P x ⊞₂ aux_sym_9505 (w.A.res P) Z)
        ≤ dist (w.aux_sym_27 P x' ⊞₂ aux_sym_9505 (w.A.res P) Z)
            ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E' i)) ⊞₂ aux_sym_9505 (w.A.res P) Z) +
          dist ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E' i)) ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.aux_sym_27 P x ⊞₂ aux_sym_9505 (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_lem_19 _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := le_trans (by norm_num) (le_trans aux_sym_1538 w.card_le_lem_138)
  have hF0 : (aux_sym_9505 w.W Z).aux_sym_181 = 0 := (w.W.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have h_step_29535 : H Z ≤ √sc.G ^ 2 := by rw [h_step_51979]; exact (aux_sym_9833.log_card_le_lem_38 aux_sym_5944).trans hH
  have hFa := aux_lem_15272 w aux_sym_5944 hsq he he1 h_step_29535
  rw [h_step_51979] at hFa
  have hsG : √sc.G ≤ sc.G := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have key := w.dist_le_lem_228 sc hω hc hx'.2.1 hx.2.1 hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (mul_nonneg h_step_35407 (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) h_step_35407]) h_step_50292
  linarith

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
