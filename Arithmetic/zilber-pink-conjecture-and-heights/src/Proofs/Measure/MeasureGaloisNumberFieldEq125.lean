module
public import Proofs.Measure.MeasureGaloisNumberField360
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs226

theorem eq_of_ring_hom_lem_145 {O K : Type} [CommRing O] [CommRing K] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)
    (ι : O →+* K) {q : ℕ} (hq : (q : O) ∈ RingHom.ker ι) {s t : O} (h : zmodDef_268 b q s = zmodDef_268 b q t) : ι s = ι t := by
  have h0 : zmodDef_268 b q (s - t) = 0 := by
    rw [← aux_eq_lem_477, map_sub, aux_eq_lem_477, aux_eq_lem_477, h, sub_self]
  rw [aux_iff_lem_1756] at h0
  have hle : Ideal.span {(q : O)} ≤ RingHom.ker ι := (Ideal.span_singleton_le_iff_mem _).2 hq
  have h1 := hle h0
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h1

theorem of_alg_hom_lem_197 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) {N : ℕ} (h : K.AuxNs421 N) :
    aux_sym_1974 p ∣ N := by
  obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := K.aux_sym_7415
  have hT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ (by linarith [K.fld_1559])
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have h_step_45884 : (100 : ℝ) ≤ g.β * aux_sym_5427 := by nlinarith [K.fld_1559]
  have h_step_40367 : (100 : ℝ) ^ 3 ≤ (g.β * aux_sym_5427) ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_45884 3
  obtain ⟨k, hk⟩ := K.fld_1039
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    have := K.fld_2857
    rw [hk, pow_zero, Nat.cast_one] at this
    linarith
  have h_step_16483 : aux_sym_1974 p ∣ K.Γ := hk ▸ dvd_pow_self _ aux_sym_6142
  exact h_step_16483.trans ((dvd_pow_self _ two_ne_zero).trans h.2.1)

theorem ring_hom_mem_of_alg_hom_lem {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) {N : ℕ} (h : K.AuxNs421 N) :
    ((N : ℕ) : 𝓞 L) ∈ RingHom.ker p.1.ι := by
  obtain ⟨m, hm⟩ := of_alg_hom_lem_197 K h
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (ring_hom_mem_lem_6 p.1.ι)

end MeasureGaloisNs226

open MeasureGaloisNs226 in
theorem ne_of_alg_hom_lem {c cF : ℕ} {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (α₀ : κ) (N : κ → ℕ)
    [∀ α, NeZero (N α)] (h_step_51285 : ∀ α, K.AuxNs421 (N α)) (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (h_step_29613 : ℕ) [NeZero h_step_29613]
    (X : aux_sym_1797 → aux_sym_8728 w.D (N α₀)) (Y : aux_sym_1797 → aux_sym_8728 w.D h_step_29613) (h_step_25476 : K.AuxNs421 h_step_29613)
    (hU : AuxNs2909 (fun o => ((fun α : {α // α ≠ α₀} => aux_sym_899 α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (h_step_45126 : aux_sym_899 α₀ = w.auxDef_6287 1 X (fun o => u * w.algHomDef_175 1 Y o)) :
    AuxNs2909 (fun o α => aux_sym_899 α o) ∧
      Indep (auxDef_7175 p (aux_sym_899 α₀)) (fun o => (X o, fun α : {α // α ≠ α₀} => aux_sym_899 α o)) := by
  set W : aux_sym_1797 → ((α : {α // α ≠ α₀}) → aux_sym_8728 w.D (N α)) := fun o α => aux_sym_899 α o
  set b := w.aux_decl_33 1
  have hW := (aux_sym_3104.1 hU).1
  have h_step_28361 : AuxNs2909 (aux_sym_352 X (aux_sym_352 W Y)) := by
    have := aux_sym_1069.aux_lem_17925 hU
      { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  have h_step_15699 : AuxNs2909 (aux_sym_352 Y (aux_sym_352 X W)) := by
    have := aux_sym_1069.aux_lem_17925 hU
      { toFun := fun t => (t.2.2, t.2.1, t.1), invFun := fun t => (t.2.2, t.2.1, t.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  obtain ⟨h_step_45997, -, h_step_33693⟩ := aux_sym_3104.1 h_step_28361
  obtain ⟨h_step_21911, -, h_step_23325⟩ := aux_sym_3104.1 h_step_15699
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨h_step_8996, h_step_26368⟩ := Indep.aux_sym_4519 h_step_45997 h_step_33693
      (fun z => Equiv.addRight (zmodDef_268 b (N α₀) (u * aux_sym_1850 b z.2)))
    have h_step_14704 : aux_sym_899 α₀ = fun ω => (Equiv.addRight (zmodDef_268 b (N α₀) (u * aux_sym_1850 b (Y ω)))) (X ω) := by
      rw [h_step_45126]; rfl
    rw [← h_step_14704] at h_step_8996 h_step_26368
    have aux_sym_7648 : Indep (aux_sym_899 α₀) W := Indep.mono h_step_26368 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 _ _)
    have hP : AuxNs2909 (aux_sym_352 (aux_sym_899 α₀) W) := aux_sym_3104.2 ⟨h_step_8996, hW, aux_sym_7648⟩
    have := aux_sym_1069.aux_lem_17925 hP (Equiv.piSplitAt α₀ (fun α => aux_sym_8728 w.D (N α))).symm
    convert this using 1
    funext o α
    simp only [Equiv.piSplitAt_symm_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  ·
    set 𝔭 : Ideal (𝓞 L) := RingHom.ker p.1.ι
    have h_step_12561 : (((p.1.P : ℕ) : ℕ) : 𝓞 L) ∈ 𝔭 := ring_hom_mem_lem_6 p.1.ι
    have aux_sym_8036 : 𝔭 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at h_step_12561
      exact p.1.P.2.ne_zero h_step_12561
    haveI hprime : 𝔭.IsPrime := RingHom.ker_isPrime _
    haveI hmax : 𝔭.IsMaximal := hprime.isMaximal aux_sym_8036
    haveI : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    let ρ : 𝓞 L →+* 𝓞 L ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
    have aux_sym_5181 : ∀ {q : ℕ}, ((q : ℕ) : 𝓞 L) ∈ 𝔭 → ((q : ℕ) : 𝓞 L) ∈ RingHom.ker ρ := by
      intro q hq; rw [Ideal.mk_ker]; exact hq
    have h_step_39904 := aux_sym_5181 (ring_hom_mem_of_alg_hom_lem K h_step_25476)
    have h_step_45238 : ρ u ≠ 0 := by
      intro h
      exact hu ((RingHom.mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have aux_sym_1264 : ∀ y y' : aux_sym_8728 w.D h_step_29613, ρ u * ρ (aux_sym_1850 b (y + y')) = ρ u * ρ (aux_sym_1850 b y) + ρ u * ρ (aux_sym_1850 b y') := by
      intro y y'
      rw [← mul_add, ← map_add]
      congr 1
      exact eq_of_ring_hom_lem_145 b ρ h_step_39904 (by rw [aux_eq_lem_2846, aux_eq_lem_9790, aux_eq_lem_2846, aux_eq_lem_2846])
    let f : aux_sym_8728 w.D h_step_29613 →+ 𝓞 L ⧸ 𝔭 := AddMonoidHom.mk' (fun y => ρ u * ρ (aux_sym_1850 b y)) aux_sym_1264
    have hf : Function.Surjective f := by
      intro r
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 (mul_right_injective₀ h_step_45238)) r
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine ⟨zmodDef_268 b h_step_29613 t, ?_⟩
      show ρ u * ρ (aux_sym_1850 b (zmodDef_268 b h_step_29613 t)) = r
      rw [← hs]
      show ρ u * ρ (aux_sym_1850 b (zmodDef_268 b h_step_29613 t)) = ρ u * ρ t
      rw [eq_of_ring_hom_lem_145 b ρ h_step_39904 (aux_eq_lem_2846 b (zmodDef_268 b h_step_29613 t))]
    have h_step_50981 : AuxNs2909 (fun o => f (Y o)) := AuxNs2909.comp h_step_21911 (aux_lem_30302 f hf)
    have h_step_53596 : Indep (fun o => f (Y o)) (aux_sym_352 X W) :=
      Indep.mono h_step_23325 (fun ω ω' h => by simp only [h]) (aux_sym_1069.aux_lem_22342 _)
    obtain ⟨-, h_step_12450⟩ := Indep.aux_sym_4519 h_step_50981 h_step_53596 (fun z => Equiv.addLeft (ρ (aux_sym_1850 b z.1)))
    let ῑ : 𝓞 L ⧸ 𝔭 →+* aux_sym_7243 p.1.P := Ideal.Quotient.lift 𝔭 p.1.ι (fun a ha => (RingHom.mem_ker).1 ha)
    have aux_sym_6804 := ring_hom_mem_of_alg_hom_lem K (h_step_51285 α₀)
    have aux_sym_446 : ∀ ω, auxDef_7175 p (aux_sym_899 α₀) ω = ῑ ((Equiv.addLeft (ρ (aux_sym_1850 b (X ω)))) (f (Y ω))) := by
      intro ω
      have h1 : auxDef_7175 p (aux_sym_899 α₀) ω = p.1.ι (aux_sym_1850 b (X ω + zmodDef_268 b (N α₀) (u * aux_sym_1850 b (Y ω)))) := by
        simp only [auxDef_7175, h_step_45126]; rfl
      rw [h1, eq_of_ring_hom_lem_145 b p.1.ι aux_sym_6804 (s := aux_sym_1850 b (X ω + zmodDef_268 b (N α₀) (u * aux_sym_1850 b (Y ω))))
        (t := aux_sym_1850 b (X ω) + u * aux_sym_1850 b (Y ω)) (by rw [aux_eq_lem_2846, aux_eq_lem_9790, aux_eq_lem_2846])]
      show _ = ῑ (ρ (aux_sym_1850 b (X ω)) + ρ u * ρ (aux_sym_1850 b (Y ω)))
      simp only [ῑ, ρ, map_add, map_mul, Ideal.Quotient.lift_mk]
    exact Indep.mono h_step_12450 (fun ω ω' h => by rw [aux_sym_446 ω, aux_sym_446 ω', h]) (aux_sym_1069.aux_lem_22342 _)

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103
